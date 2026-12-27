import SPR.N8.TailPeak.Exact
import SPR.N8.TailPeak.Mild

/-!
# Global tail separation for a frame with the actual last chord
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Frame

variable (F : Frame)

/-- Global bounds, including the case of a double real residual root. -/
theorem estimates (hl : F.m * F.p < F.h * F.l) (h : F.L.p ≤ F.y ^ 2) :
    (7 * F.y < 5 * F.j ∧ 7 * F.y < 4 * F.p) ∧
    (-F.y ≤ F.L.m → 2 * F.y < F.j ∧ 33 * F.y < 13 * F.p) := by
  obtain ⟨P,hp⟩ := F.obtain_point
  subst F
  have hs : P.j*P.t < P.h*P.l :=
    (mul_lt_mul P.jm P.tp.le P.pos P.pm'.le).trans hl
  exact ⟨P.mild h hs,fun hm => P.strong h hm hs⟩

end Frame

end
end SPR.N8.TailPeak
