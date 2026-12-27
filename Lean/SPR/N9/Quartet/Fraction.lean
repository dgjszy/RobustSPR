import SPR.N9.Quartet.AllSizes

/-!
# The physical relative share and the untruncated value bound
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} [L.Active] (I : Plot L)


def share := I.r / (L.m / L.p)
def basic := L.p ^ 2 * I.q / L.m

theorem share_pos : 0 < I.share := div_pos I.rp (div_pos L.mpos L.pp)
theorem share_lt : I.share < 1 := (div_lt_one (div_pos L.mpos L.pp)).mpr I.relative
theorem restore : L.m / L.p * I.share = I.r := mul_div_cancel₀ _ (div_pos L.mpos L.pp).ne'
theorem basic_pos : 0 < I.basic := div_pos (mul_pos (sq_pos_of_pos L.pp) I.qp) L.mpos

theorem match_share :
    L.m * I.share * (1 + L.W.coeff 4) = L.p * I.Zed L.m * I.e * I.q := by
  have he := I.restore
  unfold r at he
  rw [div_mul_eq_mul_div,div_eq_div_iff L.pp.ne' I.bp.ne'] at he
  rw [←I.shift]
  linear_combination I.e * I.q * he

theorem size :
    I.share * (1 + L.W.coeff 4) < L.p * (L.m - L.v) * I.e * I.q * I.W * I.g₀ := by
  apply lt_of_mul_lt_mul_left _ L.mpos.le
  rw [←mul_assoc,I.match_share]
  linarith only [mul_lt_mul_of_pos_left I.budget (mul_pos (mul_pos L.pp I.ep) I.qp)]

end Plot

end
end SPR.N9.Quartet

