import Ax.Parsing
import Ax.Diagnostics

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

def fromParseError (source : String) (err : Ax.Parsing.ParseError) : Diagnostic :=
  { code := err.code
    severity := .error
    position := positionAt source err.offset
    message := s!"Expected {err.expected}; found {err.found}."
    suggestion := s!"Supply {err.expected} or correct the unexpected input." }

def fromStaticError (source : String) (declarations : List Ax.Parsing.LocatedDeclaration)
    (err : Ax.ProgramChecking.Diagnostic) : Diagnostic :=
  let offset := (declarations[err.declarationIndex]?.map Ax.Parsing.LocatedDeclaration.offset).getD 0
  let info := Ax.Diagnostics.staticInfo err.problem
  { code := info.code
    severity := .error
    position := positionAt source offset
    message := if err.subject.isEmpty then info.message else s!"{info.message} Subject: {err.subject}."
    suggestion := info.suggestion }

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
