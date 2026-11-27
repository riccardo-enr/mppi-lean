import Lake
open Lake DSL

package MppiLean where
  version := v!"0.1.0"
  keywords := #["math"]
  leanOptions := #[
    { name := `pp.unicode.fun, value := .ofBool true },
    { name := `relaxedAutoImplicit, value := .ofBool false },
    { name := `weak.linter.mathlibStandardSet, value := .ofBool true },
    { name := `maxSynthPendingDepth, value := .ofNat 3 }
  ]

require "leanprover-community" / "mathlib" @ git "v4.36.0"

@[default_target]
lean_lib MppiLean

lean_lib Tutorial where
  globs := #[.submodules `Tutorial]
  leanOptions := #[{ name := `weak.linter.mathlibStandardSet, value := .ofBool false }]

-- LeanTeX slides: `lake exec GenerateSlides` (or :LeanTexBuild) -> build/slides.pdf
require LeanTeX from git "https://github.com/riccardo-enr/LeanTeX" @ "lean-4.36" -- fork: upstream main fails on Lean 4.36

lean_lib Slides where
  leanOptions := #[{ name := `weak.linter.mathlibStandardSet, value := .ofBool false }]

-- written by hand (not by LeanTeX's bootstrap) so it imports only `Slides`
lean_exe GenerateSlides where
  root := `GenerateSlides
