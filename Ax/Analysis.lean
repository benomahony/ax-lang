import Ax.Parsing
import Ax.ProgramChecking

namespace Ax.Analysis

structure Position where
  offset : Nat
  line : Nat
  column : Nat
  deriving Repr, DecidableEq

/-- Human-facing line and column are one-based Unicode code-point counts.
    LSP's zero-based UTF-16 positions require a separate protocol conversion. -/
def positionAt (source : String) (offset : Nat) : Position :=
  let consumed := source.toList.take offset
  let (line, column) := consumed.foldl (fun (line, column) c =>
    if c == '\n' then (line + 1, 1) else (line, column + 1)) (1, 1)
  ⟨consumed.length, line, column⟩

inductive Severity where
  | error
  | warning
  deriving Repr, DecidableEq

structure Diagnostic where
  code : String
  severity : Severity
  position : Position
  message : String
  suggestion : String
  deriving Repr

private def staticMessage : Ax.ProgramChecking.Problem → String × String
  | .duplicateType => ("Type is declared more than once.", "Keep one declaration for this type.")
  | .duplicateEntity => ("A finite type contains duplicate entities.", "Remove repeated entities from the type.")
  | .duplicateRelation => ("Relation or definition is declared more than once.", "Give each relation a unique name.")
  | .duplicateParameter => ("A parameter name is repeated.", "Give each parameter a distinct name.")
  | .duplicateObligation => ("Proof obligation is declared more than once.", "Give each obligation a unique name.")
  | .unknownType => ("Type is not declared.", "Declare the finite type or correct its name.")
  | .unknownRelation => ("Relation is not declared.", "Declare the relation or correct its name.")
  | .factOnDefinition => ("A derived relation cannot receive a primitive fact.", "State facts only about primitive relations.")
  | .invalidFact => ("Fact does not match its relation signature.", "Check the argument count and entity types.")
  | .invalidDefinition => ("Definition body is not well typed.", "Check relation signatures, variable scope and quantifier types.")
  | .nonPositiveDefinition => ("Definition contains negation or implication.", "Use positive expressions in definitions; reserve negation and implication for assertions and queries.")
  | .invalidAssertion => ("Assertion is not well typed.", "Check its relation signatures and variable scope.")
  | .invalidProof => ("Proof proposition is not well typed.", "Check its relation signatures and variable scope.")
  | .unknownObligation => ("Referenced proof obligation is not declared.", "Declare the obligation or correct its name.")
  | .repeatedObligation => ("Proof obligation is referenced more than once.", "List each obligation at most once.")
  | .invalidQuery => ("Set query is not well typed.", "Check its binder, relation signatures and variable scope.")

def fromParseError (source : String) (err : Ax.Parsing.ParseError) : Diagnostic :=
  { code := err.code
    severity := .error
    position := positionAt source err.offset
    message := s!"Expected {err.expected}; found {err.found}."
    suggestion := s!"Supply {err.expected} or correct the unexpected input." }

def fromStaticError (source : String) (declarations : List Ax.Parsing.LocatedDeclaration)
    (err : Ax.ProgramChecking.Diagnostic) : Diagnostic :=
  let offset := (declarations[err.declarationIndex]?.map Ax.Parsing.LocatedDeclaration.offset).getD 0
  let (message, suggestion) := staticMessage err.problem
  { code := err.problem.code
    severity := .error
    position := positionAt source offset
    message := if err.subject.isEmpty then message else s!"{message} Subject: {err.subject}."
    suggestion := suggestion }

structure CheckedSource where
  declarations : List Ax.Parsing.LocatedDeclaration
  environment : Ax.ProgramChecking.Environment
  deriving Repr

/-- Single source-analysis entry point for CLI, conformance and future LSP.
    The current underlying parser and checker stop at their first error. -/
def checkSource (source : String) : Except Diagnostic CheckedSource := do
  let declarations ← match Ax.Parsing.parseLocated source with
    | .ok ds => .ok ds
    | .error err => .error (fromParseError source err)
  let environment ← match Ax.ProgramChecking.checkProgram (declarations.map Ax.Parsing.LocatedDeclaration.value) with
    | .ok env => .ok env
    | .error err => .error (fromStaticError source declarations err)
  pure ⟨declarations, environment⟩

def Diagnostic.render (d : Diagnostic) (path : String) : String :=
  let level := match d.severity with
    | .error => "error"
    | .warning => "warning"
  s!"{path}:{d.position.line}:{d.position.column}: {level}[{d.code}]: {d.message}\n  Help: {d.suggestion}"

end Ax.Analysis
