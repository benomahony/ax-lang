# Ax

A language for reasoning.

## Run a finite reasoning programme

Ax is implemented in Lean 4. Install elan and use the pinned toolchain:

```sh
lake build
lake exe ax check examples/family.ax
lake exe ax run examples/family.ax
```

Expected output from the run:

```text
Assert: satisfied
Find: certain {Alice, Bob}; possible {Alice, Bob}
```

The build elaborates the formal definitions and theorems and runs conformance guards against the real evaluator. CI also checks actual source files and golden CLI results.

## Semantics and current limits

- Finite types, typed relations, positive recursive definitions and finite quantifiers.
- Closed relations treat unstated facts as false. Open relations permit unknown facts.
- Assertions must hold in every admissible world. Definition-local assertions are universally quantified over their parameters and never add facts.
- Proof requests distinguish entailment, refutation, contingency and inconsistent premises. An entailment depending on an unresolved deferred proof is conditional.
- Set queries report certain and possible members. Possible membership includes certain membership.
- `ax check` checks syntax and static types. `ax run` additionally grounds and executes the programme. A failed assertion exits 1; a refuted proof is a valid reasoning result and exits 0 if no assertion or execution error occurs.

This is a finite reference implementation, not a finished language. Open-world reasoning has a default limit of 12 free atoms. Grounding can grow exponentially. The full evaluator and grounding soundness/completeness relative to the declarative specification are not yet proved. Runtime diagnostics, source ranges, formatter, lint policy and language server remain incomplete.

Temporal, probabilistic and causal reasoning will receive their own formal semantics before implementation.
