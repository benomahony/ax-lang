# Ax

A language for reasoning.

## Run a finite reasoning programme

Ax is implemented in Lean 4. Install elan and use the pinned toolchain:

```sh
lake build
lake exe ax check examples/family.ax
lake exe ax examples/family.ax
```

Expected output from the run:

```text
Assert: satisfied
Find: certain {Alice, Bob}; possible {Alice, Bob}
```

The build elaborates the formal definitions and theorems and runs conformance guards against the real evaluator. CI also checks actual source files and golden CLI results.

## Interactive use

Run `ax` with no arguments to open a REPL on a terminal. Declarations and facts persist across submissions. A failed assertion or invalid submission leaves the previous environment unchanged. Queries and proof requests are not retained. Incomplete input uses a continuation prompt; Ctrl-D exits.

When standard input is redirected, `ax` executes the entire input as one programme without prompts:

```sh
ax < examples/family.ax
```

There are no separate run, lint or repl subcommands. Static analysis is shared by all execution modes.

## Developer tools

```sh
ax fmt examples/family.ax
ax explain unknown-type
ax lsp
ax --version
```

The formatter rewrites syntactically valid files in place and leaves invalid source unchanged. The language server uses standard JSON-RPC over stdin/stdout, with full-document synchronization and diagnostics from the same source checker as the CLI.

## Semantics and current limits

- Finite types, typed relations, positive recursive definitions and finite quantifiers.
- Closed relations treat unstated facts as false. Open relations permit unknown facts.
- Assertions must hold in every admissible world. Definition-local assertions are universally quantified over their parameters and never add facts.
- Proof requests distinguish entailment, refutation, contingency and inconsistent premises. An entailment depending on an unresolved deferred proof is conditional.
- Set queries report certain and possible members. Possible membership includes certain membership.
- `ax check` checks syntax and static types. `ax file.ax` additionally grounds and executes the programme. A failed assertion exits 1; a refuted proof is a valid reasoning result and exits 0 if no assertion or execution error occurs.

This is a finite reference implementation, not a finished language. Open-world reasoning has a default limit of 12 free atoms. Grounding can grow exponentially. The full evaluator and grounding soundness/completeness relative to the declarative specification are not yet proved. Runtime diagnostics, precise source ranges, richer formatting, lint policy and language-server completion/navigation remain incomplete.

Temporal, probabilistic and causal reasoning will receive their own formal semantics before implementation.
