import SPR.N8.Price44.Gain
import SPR.N8.Price44.Cost

/-!
# Removing the common positive weight to cover the open face at i = 0
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

variable {A : Model} {c : Cell} (C : Bounds A c)

include C

omit C in
theorem factor (A : Model) : 1 ≤ A.m + (1 - A.m) / A.k := by
  rw [← sub_le_iff_le_add',le_div_iff₀ A.kp]
  exact mul_le_of_le_one_right (sub_nonneg.mpr A.m1) A.k1.le

omit C in
theorem small (H : Inputs A) :
    (1 - A.i) * (1 - A.z * (1 - A.t)) * (1 - A.z * (1 - A.J)) <
      (A.d + A.V + A.m * A.F * A.psi) * A.i := by
  let N := 1-A.t*A.J+(A.b-A.z)*(1-A.t)*(1-A.J)
  have h₁ := mul_lt_one_of_nonneg_of_lt_one_left A.tp.le A.one A.j1.le
  have hn : 0 ≤ N := add_nonneg (sub_pos.mpr h₁).le (mul_nonneg (mul_nonneg
    (sub_pos.mpr A.zb).le (sub_pos.mpr A.one).le) A.y.le)
  have hh := mul_nonneg (sub_pos.mpr A.i1).le hn
  have hf := one_le_pow₀ (factor A) (n := 2)
  have hs := H.first
  have hv := mul_le_mul_of_nonneg_left hf (mul_pos A.gp (A.bp.trans_le (dbL A))).le
  rw [mul_one] at hv
  have hu := mul_le_mul_of_nonneg_left (dbL A) A.gp.le
  have hp : A.g*A.b < A.H*(A.d+A.V+A.m*A.F*A.psi) := hu.trans_lt (hv.trans_lt hs)
  have hg := mul_le_mul_of_nonneg_right H.g₃ A.bp.le
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ A.bp.ne'] at hg
  apply lt_of_mul_lt_mul_left _ A.Hp.le
  unfold N at hh
  linarith only [hg,mul_nonneg hh A.bp.le,mul_lt_mul_of_pos_right hp A.ip]

end Test

end
end SPR.N8.Price44
