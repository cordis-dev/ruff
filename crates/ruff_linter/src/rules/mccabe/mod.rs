//! Rules from [mccabe](https://pypi.org/project/mccabe/).
pub(crate) mod rules;
pub mod settings;

#[cfg(test)]
mod tests {
    use std::path::Path;

    use anyhow::Result;
    use test_case::test_case;

    use ruff_db::diagnostic::Diagnostic;

    use crate::registry::Rule;
    use crate::settings::LinterSettings;
    use crate::settings::types::{CompiledPerFileIgnoreList, PerFileIgnore, PreviewMode};
    use crate::test::{test_path, test_snippet};
    use crate::{UnresolvedRuleSelector, assert_diagnostics};

    #[test_case(0)]
    #[test_case(3)]
    #[test_case(10)]
    fn max_complexity_zero(max_complexity: usize) -> Result<()> {
        let snapshot = format!("max_complexity_{max_complexity}");
        let diagnostics = test_path(
            Path::new("mccabe/C901.py"),
            &LinterSettings {
                mccabe: super::settings::Settings { max_complexity },
                ..LinterSettings::for_rules(vec![Rule::ComplexStructure])
            },
        )?;
        assert_diagnostics!(snapshot, diagnostics);
        Ok(())
    }

    #[test_case(
        r"
        def f():  # noqa
            try:
                pass
            except:  # noqa
                pass
    ";
        "line noqa"
    )]
    #[test_case(
        r"
        # ruff: noqa
        def f():
            try:
                pass
            except:
                pass
    ";
        "ruff file noqa"
    )]
    #[test_case(
        r"
        # flake8: noqa
        def f():
            try:
                pass
            except:
                pass
    ";
        "flake8 file noqa"
    )]
    #[test_case(
        r"
        def f():  # ruff: ignore[C901]
            try:
                pass
            except:  # ruff: ignore[E722]
                pass
    ";
        "ruff ignore"
    )]
    #[test_case(
        r"
        # ruff: disable[C901, E722]
        def f():
            try:
                pass
            except:
                pass
        # ruff: enable[C901, E722]
    ";
        "ruff disable block"
    )]
    fn complexity_ignores_suppressions(source: &str) {
        let settings = LinterSettings::for_rules(vec![Rule::ComplexStructure, Rule::BareExcept]);
        assert_eq!(codes(&test_snippet(source, &settings)), ["C901"]);
    }

    #[test]
    fn complexity_ignores_per_file_ignores() -> Result<()> {
        let settings = LinterSettings {
            per_file_ignores: CompiledPerFileIgnoreList::resolve(
                vec![PerFileIgnore::new(
                    "*".to_string(),
                    vec![UnresolvedRuleSelector::cli("ALL")],
                    None,
                )],
                PreviewMode::Disabled,
            )?,
            ..LinterSettings::for_rules(vec![Rule::ComplexStructure, Rule::BareExcept])
        };
        let source = r"
        def f():
            try:
                pass
            except:
                pass
        ";
        assert_eq!(codes(&test_snippet(source, &settings)), ["C901"]);
        Ok(())
    }

    #[test_case(
        r"
        # ruff: noqa: C901
        def f():
            pass
    ";
        "file noqa"
    )]
    #[test_case(
        r"
        def f():  # noqa: C901
            pass
    ";
        "line noqa"
    )]
    #[test_case(
        r"
        def f():  # ruff: ignore[C901]
            pass
    ";
        "ruff ignore"
    )]
    #[test_case(
        r"
        # ruff: disable[C901]
        def f():
            pass
        # ruff: enable[C901]
    ";
        "ruff disable block"
    )]
    fn complexity_suppression_is_unused(source: &str) {
        let settings =
            LinterSettings::for_rules(vec![Rule::ComplexStructure, Rule::UnusedSuppressionComment]);
        let mut codes = codes(&test_snippet(source, &settings));
        codes.sort();
        assert_eq!(codes, ["C901", "RUF100"]);
    }

    fn codes(diagnostics: &[Diagnostic]) -> Vec<String> {
        diagnostics
            .iter()
            .filter_map(|diagnostic| diagnostic.secondary_code().map(ToString::to_string))
            .collect()
    }
}
