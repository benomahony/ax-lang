# Ax

A language for reasoning.

## Bootstrap: finite reasoning core

Lean 4 only. Install elan and run:

```sh
lake build Ax
lake build ax
lake exe ax demo
```

The build elaborates the formal definitions and theorems and executes 16 conformance guards against the real evaluator. CI runs these on the pinned toolchain for pull requests and main.

This is a draft ground relational core, not a finished language. The example in examples/family.ax is target syntax only. Assertions check conclusions without adding premises. Open-world reasoning enumerates completions with a default limit of 12 free atoms. Optional premise contexts preserve dependencies; an entailment with a deferred premise is conditional. Full evaluator soundness and completeness relative to the declarative specification are not yet proved.

Next: establish a green baseline, formalise syntax and typing, then implement parsing and grounding of family.ax, definition-local assertions, actionable diagnostics, formatter, linter and language server. Temporal, probabilistic and causal reasoning will receive their own formal semantics before implementation.
