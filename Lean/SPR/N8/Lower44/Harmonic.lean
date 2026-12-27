import SPR.N8.Lower44.Width
import SPR.N8.Lower44.Late
import SPR.N8.Radius.Exclude

/-!
# The sharp radius bound for an actual quartic and cubic
-/

namespace SPR.N8.Lower44

open Polynomial

noncomputable section

open TailPeak Five Radius

namespace Roots

variable {F : Frame} (R : Roots F)

include R in
theorem harmonic (hl : F.m * F.p < F.h * F.l) :
    2 * F.L.m * F.h * F.j < F.L.p * (F.h + F.j) := by
  by_contra! hh
  have h : Radius.Small F := hh
  have ht := R.estimate h F.hl.le (by simp [Layout.X])
  exact noPayments (g := R.g) (n := R.n)
    ⟨R.gp,h,R.estimate h le_rfl (by simp [Layout.X]),by linarith only [ht],R.constant h⟩ hl

end Roots

end
end SPR.N8.Lower44
