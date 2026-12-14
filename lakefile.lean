import Lake
open Lake DSL

package ax where

lean_lib Ax where

@[default_target]
lean_exe ax where
  root := `Main
