import CaccettaHaggkvistFlagAlgebraSystems.ChcCover0
import CaccettaHaggkvistFlagAlgebraSystems.ChcCover1
import CaccettaHaggkvistFlagAlgebraSystems.ChcCover2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

theorem checked_all (a b c d e f : Mark) : Checked a b c d e f := by
  cases a <;> cases b <;> cases c
  · exact cover000 d e f
  · exact cover001 d e f
  · exact cover002 d e f
  · exact cover010 d e f
  · exact cover011 d e f
  · exact cover012 d e f
  · exact cover020 d e f
  · exact cover021 d e f
  · exact cover022 d e f
  · exact cover100 d e f
  · exact cover101 d e f
  · exact cover102 d e f
  · exact cover110 d e f
  · exact cover111 d e f
  · exact cover112 d e f
  · exact cover120 d e f
  · exact cover121 d e f
  · exact cover122 d e f
  · exact cover200 d e f
  · exact cover201 d e f
  · exact cover202 d e f
  · exact cover210 d e f
  · exact cover211 d e f
  · exact cover212 d e f
  · exact cover220 d e f
  · exact cover221 d e f
  · exact cover222 d e f

end Chc
