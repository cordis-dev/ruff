use ruff_macros::{ViolationMetadata, derive_message_formats};
use ruff_python_ast::identifier::Identifier;
use ruff_python_ast::visitor::{Visitor, walk_expr};
use ruff_python_ast::{self as ast, BoolOp, ExceptHandler, Expr, Stmt};

use crate::Violation;
use crate::codes::Category;

use crate::checkers::ast::Checker;

/// ## What it does
/// Reports the complexity of every function, and flags functions whose
/// complexity exceeds `lint.mccabe.max-complexity`.
///
/// The complexity is reported for every function, including those within the
/// configured maximum, so that complexity can be tracked across a whole
/// codebase. Functions within the maximum are reported with their score
/// instead of being flagged as too complex.
///
/// To keep that record complete, this rule's diagnostics can't be suppressed:
/// `noqa` comments, `ruff: noqa`, `ruff: ignore` and `ruff: disable` comments,
/// and `lint.per-file-ignores` have no effect on them.
///
/// ## Why is this bad?
/// The complexity of a function measures how many distinct paths a reader has
/// to follow to understand it. A function starts at a complexity of 0, and each
/// of the following adds 1:
///
/// - an `if` statement, and each of its `elif` and `else` clauses
/// - a `for` or `while` loop, and its `else` clause
/// - a `match` statement, and each unguarded `case` with an irrefutable pattern,
///   such as `case _:`
/// - the `except` clauses of a `try` statement (1 in total, however many there
///   are), and its `else` clause
/// - each sequence of the same boolean operator in the condition of an `if`,
///   `elif` or `while`, or in a `case` guard: `a and b and c` adds 1, while
///   `(a and b) or (c and d)` adds 3
///
/// The control flow of nested functions and classes counts towards the
/// function that contains them, but a nested function definition does not
/// itself add to the score.
///
/// Functions with a high complexity are hard to understand and maintain.
///
/// ## Example
/// ```python
/// def normalize_status(status):
///     if status == "new":
///         return "queued"
///     if status == "queued":
///         return "running"
///     if status == "running":
///         return "done"
///     if status == "failed":
///         return "retry"
///     if status == "cancelled":
///         return "closed"
///     return "unknown"
/// ```
///
/// Use instead:
///
/// ```python
/// STATUS_TRANSITIONS = {
///     "new": "queued",
///     "queued": "running",
///     "running": "done",
///     "failed": "retry",
///     "cancelled": "closed",
/// }
///
///
/// def normalize_status(status):
///     return STATUS_TRANSITIONS.get(status, "unknown")
/// ```
///
/// Note that this example assumes a `lint.mccabe.max-complexity` of 4 or less for the initial
/// code to be flagged as too complex, because it only has a complexity of 5.
///
/// ## Options
/// - `lint.mccabe.max-complexity`
#[derive(ViolationMetadata)]
#[violation_metadata(stable_since = "v0.0.127", category = Category::Restriction)]
pub(crate) struct ComplexStructure {
    name: String,
    complexity: usize,
    max_complexity: usize,
}

impl Violation for ComplexStructure {
    #[derive_message_formats]
    fn message(&self) -> String {
        let ComplexStructure {
            name,
            complexity,
            max_complexity,
        } = self;
        if complexity > max_complexity {
            format!("`{name}` is too complex ({complexity} > {max_complexity})")
        } else {
            format!("`{name}` has a complexity of {complexity} (max {max_complexity})")
        }
    }
}

/// Returns the number of sequences of the same boolean operator anywhere in `expr`:
/// `a and b and c` contains one, `(a and b) or (c and d)` contains three, and
/// `not (a and b)` contains one.
fn get_expression_complexity(expr: &Expr) -> usize {
    let mut counter = BoolOpSequenceCounter::default();
    counter.visit_expr(expr);
    counter.count
}

#[derive(Default)]
struct BoolOpSequenceCounter {
    /// The operator of the boolean operation that directly contains the expression being
    /// visited, if any. An operand of `a and (b and c)` continues the same `and` sequence,
    /// while an operand inside another kind of expression, such as `not (b and c)`, starts
    /// a new one.
    parent_op: Option<BoolOp>,
    count: usize,
}

impl Visitor<'_> for BoolOpSequenceCounter {
    fn visit_expr(&mut self, expr: &Expr) {
        let op = expr.as_bool_op_expr().map(|bool_op| bool_op.op);
        if op.is_some() && op != self.parent_op {
            self.count += 1;
        }
        let outer_op = std::mem::replace(&mut self.parent_op, op);
        walk_expr(self, expr);
        self.parent_op = outer_op;
    }
}

fn get_complexity_number(stmts: &[Stmt]) -> usize {
    let mut complexity = 0;
    for stmt in stmts {
        match stmt {
            Stmt::If(ast::StmtIf {
                test,
                body,
                elif_else_clauses,
                ..
            }) => {
                complexity += 1;
                complexity += get_expression_complexity(test);
                complexity += get_complexity_number(body);

                for clause in elif_else_clauses {
                    complexity += 1;

                    if let Some(test) = &clause.test {
                        complexity += get_expression_complexity(test);
                    }

                    complexity += get_complexity_number(&clause.body);
                }
            }
            Stmt::For(ast::StmtFor { body, orelse, .. }) => {
                complexity += 1;
                complexity += get_complexity_number(body);
                complexity += get_else_complexity(orelse);
            }
            Stmt::While(ast::StmtWhile {
                test, body, orelse, ..
            }) => {
                complexity += 1;
                complexity += get_expression_complexity(test);
                complexity += get_complexity_number(body);
                complexity += get_else_complexity(orelse);
            }
            Stmt::Match(ast::StmtMatch { cases, .. }) => {
                complexity += 1;

                for case in cases {
                    if let Some(guard) = &case.guard {
                        complexity += get_expression_complexity(guard);
                    } else if case.pattern.is_irrefutable() {
                        // A case that matches anything acts like the `else` of an `if`. A guarded
                        // case never does, because the guard can still reject the subject, as in
                        // `case x if x > 0:`.
                        complexity += 1;
                    }

                    complexity += get_complexity_number(&case.body);
                }
            }
            Stmt::Try(ast::StmtTry {
                body,
                handlers,
                orelse,
                finalbody,
                ..
            }) => {
                complexity += get_complexity_number(body);

                if !handlers.is_empty() {
                    complexity += 1;
                }

                complexity += get_else_complexity(orelse);
                complexity += get_complexity_number(finalbody);

                for handler in handlers {
                    let ExceptHandler::ExceptHandler(ast::ExceptHandlerExceptHandler {
                        body, ..
                    }) = handler;
                    complexity += get_complexity_number(body);
                }
            }
            Stmt::With(ast::StmtWith { body, .. })
            | Stmt::FunctionDef(ast::StmtFunctionDef { body, .. })
            | Stmt::ClassDef(ast::StmtClassDef { body, .. }) => {
                complexity += get_complexity_number(body);
            }
            _ => {}
        }
    }
    complexity
}

/// Returns the complexity of the `else` clause of a `for`, `while` or `try` statement: 1 for
/// the clause itself, if there is one, plus the complexity of its body.
fn get_else_complexity(orelse: &[Stmt]) -> usize {
    if orelse.is_empty() {
        0
    } else {
        1 + get_complexity_number(orelse)
    }
}

/// C901
pub(crate) fn function_is_too_complex(
    checker: &Checker,
    stmt: &Stmt,
    name: &str,
    body: &[Stmt],
    max_complexity: usize,
) {
    let complexity = get_complexity_number(body);
    checker.report_diagnostic(
        ComplexStructure {
            name: name.to_string(),
            complexity,
            max_complexity,
        },
        stmt.identifier(),
    );
}

#[cfg(test)]
mod tests {
    use anyhow::Result;

    use ruff_python_ast::Suite;
    use ruff_python_parser::parse_module;

    use super::get_complexity_number;

    fn parse_suite(source: &str) -> Result<Suite> {
        Ok(parse_module(source)?.into_suite())
    }

    #[test]
    fn trivial() -> Result<()> {
        let source = r"
def trivial():
    pass
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 0);
        Ok(())
    }

    #[test]
    fn expr_as_statement() -> Result<()> {
        let source = r"
def expr_as_statement():
    0xF00D
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 0);
        Ok(())
    }

    #[test]
    fn sequential() -> Result<()> {
        let source = r"
def sequential(n):
    k = n + 4
    s = k + n
    return s
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 0);
        Ok(())
    }

    #[test]
    fn if_elif_else_dead_path() -> Result<()> {
        let source = r#"
def if_elif_else_dead_path(n):
    if n > 3:                       # +1
        return "bigger than three"
    elif n > 4:                     # +1
        return "is never executed"
    else:                           # +1
        return "smaller than or equal to three"
"#;
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 3);
        Ok(())
    }

    #[test]
    fn nested_ifs() -> Result<()> {
        let source = r#"
def nested_ifs():
    if n > 3:                                   # +1
        if n > 4:                               # +1
            return "bigger than four"
        else:                                   # +1
            return "bigger than three"
    else:                                       # +1
        return "smaller than or equal to three"
"#;
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 4);
        Ok(())
    }

    #[test]
    fn for_loop() -> Result<()> {
        let source = r"
def for_loop():
    for i in range(10):
        print(i)
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 1);
        Ok(())
    }

    #[test]
    fn for_else() -> Result<()> {
        let source = r"
def for_else(mylist):
    for i in mylist:  # +1
        print(i)
    else:             # +1
        print(None)
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 2);
        Ok(())
    }

    #[test]
    fn recursive() -> Result<()> {
        let source = r"
def recursive(n):
    if n > 4:           # +1
        return f(n - 1)
    else:               # +1
        return n
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 2);
        Ok(())
    }

    #[test]
    fn nested_functions() -> Result<()> {
        let source = r"
def nested_functions():
    def a():
        def b():
            pass

        b()

    a()
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 0);
        Ok(())
    }

    #[test]
    fn try_else() -> Result<()> {
        let source = r"
def try_else():
    try:
        print(1)
    except TypeA: # +1
        print(2)
    except TypeB: # 0
        print(3)
    else:         # +1
        print(4)
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 2);
        Ok(())
    }

    #[test]
    fn nested_try_finally() -> Result<()> {
        let source = r"
def nested_try_finally():
    try:
        try:
            print(1)
        finally:
            print(2)
    finally:
        print(3)
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 0);
        Ok(())
    }

    #[test]
    fn foobar() -> Result<()> {
        let source = r"
async def foobar(a, b, c):
    await whatever(a, b, c)
    if await b:             # +1
        pass
    async with c:
        pass
    async for x in a:       # +1
        pass
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 2);
        Ok(())
    }

    #[test]
    fn annotated_assign() -> Result<()> {
        let source = r"
def annotated_assign():
    x: Any = None
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 0);
        Ok(())
    }

    #[test]
    fn class() -> Result<()> {
        let source = r"
class Class:
    def handle(self, *args, **options):
        if args:                        # +1
            return

        class ServiceProvider:
            def a(self):
                pass

            def b(self, data):
                if not args:            # +1
                    pass

        class Logger:
            def c(*args, **kwargs):
                pass

            def error(self, message):
                pass

            def info(self, message):
                pass

            def exception(self):
                pass

        return ServiceProvider(Logger())
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 2);
        Ok(())
    }

    #[test]
    fn finally() -> Result<()> {
        let source = r"
def process_detect_lines():
    try:
        pass
    finally:
        pass
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 0);
        Ok(())
    }

    #[test]
    fn if_in_finally() -> Result<()> {
        let source = r#"
def process_detect_lines():
    try:
        pass
    finally:
        if res:
            errors.append(f"Non-zero exit code {res}")
"#;
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 1);
        Ok(())
    }

    #[test]
    fn with() -> Result<()> {
        let source = r"
def with_lock():
    with lock:
        if foo:
            print('bar')
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 1);
        Ok(())
    }

    #[test]
    fn simple_match_case() -> Result<()> {
        let source = r"
def f():
    match subject:
        case 2:
            print('foo')
        case _:
            print('bar')
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 2);
        Ok(())
    }

    #[test]
    fn multiple_match_case() -> Result<()> {
        let source = r"
def f():
    match subject:
        case 2:
            print('foo')
        case 3:
            print('bar')
        case 4:
            print('bar')
        case _:
            print('baz')
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 2);
        Ok(())
    }

    #[test]
    fn named_catch_all_match_case() -> Result<()> {
        let source = r"
def f():
    match subject:
        case 2:
            print('hello')
        case x:
            print(x)
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 2);
        Ok(())
    }

    #[test]
    fn match_case_catch_all_with_sequence() -> Result<()> {
        let source = r"
def f():
    match subject:          # +1
        case 2:
            print('hello')
        case 5 | _:         # +1 for _
            print(x)
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 2);
        Ok(())
    }

    #[test]
    fn counts_multiple_same_logical_expression_sequences_as_one() -> Result<()> {
        let source = r"
def f(a, b, c):
    if a and b and c:  # +1 for if; +1 for all and
        pass
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 2);
        Ok(())
    }

    #[test]
    fn counts_multiple_mixed_logical_expression_sequences_separately() -> Result<()> {
        let source = r"
def f(a, b, c, d, e):
    if (a and b and c) or d or e:  # +1 for if; +1 for all and; +1 for all or
        pass
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 3);
        Ok(())
    }

    #[test]
    fn counts_for_each_new_logical_expression_sequence_even_if_it_was_used_before() -> Result<()> {
        let source = r"
def f(a, b, c, d):
    if (a and b) or (c and d):   # +1 for if; +1 for and; +1 for or; +1 for and (new)
        pass
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 4);
        Ok(())
    }

    #[test]
    fn while_with_logical_expression() -> Result<()> {
        let source = r"
def test_while():
    while a and b:  # +1 for while, +1 for and
        pass
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 2);
        Ok(())
    }

    #[test]
    fn match_with_guard_logical_expression() -> Result<()> {
        let source = r"
def test_match(value):
    match value:                   # +1
        case 1 if (a and b) or c:  # +1 for and, +1 for or
            pass
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 3);
        Ok(())
    }

    #[test]
    fn match_guarded_capture_is_not_a_catch_all() -> Result<()> {
        let source = r"
def f(value):
    match value:           # +1
        case x if x > 0:   # 0, the guard can still fail
            pass
        case _:            # +1
            pass
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 2);
        Ok(())
    }

    #[test]
    fn counts_logical_expression_sequences_inside_other_expressions() -> Result<()> {
        let source = r"
def f(a, b, c, d):
    if not (a and b) or c == (d or a):  # +1 for if; +1 for or; +1 for and; +1 for inner or
        pass
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 4);
        Ok(())
    }

    #[test]
    fn else_in_while() -> Result<()> {
        let source = r"
def while_else(condition):
    while condition:       # +1
        print('in while')
    else:                  # +1
        print('in else')
";
        let stmts = parse_suite(source)?;
        assert_eq!(get_complexity_number(&stmts), 2);
        Ok(())
    }
}
