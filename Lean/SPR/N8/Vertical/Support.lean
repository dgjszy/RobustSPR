import SPR.N8.Vertical.Mapped

/-!
# Control of the two other weak roots and the negative late centre
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Projection
open Horizontal (node Frame quadAt)

namespace Mapped

variable {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

open Horizontal (chi chi_one chi_pos chi_lt mixed)

theorem weak_bound :
    0 < chi P.c P.d P.r ∧ chi P.c P.d P.r < F.O ∧
    1 < chi P.c P.d P.j ∧ F.s * chi P.c P.d P.j < F.h := by
  refine ⟨chi_pos P.rc P.cd,?_,chi_one P.cd P.dj,by rw [p.j]; exact F.sl⟩
  rw [← p.O]
  simpa [chi] using chi_lt P.rp P.rc P.cd

theorem neg (hm : P.b < P.M.m) : -C.n ≤ C.g := by
  have h := p.second
  apply le_of_sq_le_sq _ C.gp.le
  rw [neg_sq]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.dp)
  rw [← mul_pow,h.mx,pow_two (P.M.val P.d),← mul_assoc,h.sq]
  unfold Twin.Pair.val Twin.quad mixed
  linarith only [mul_nonneg (sq_nonneg (P.d-P.c))
    (sub_nonneg.mpr (P.M.bound (P.bp.trans hm).le))]

end Mapped

end
end SPR.N8.Vertical
