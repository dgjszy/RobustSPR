import SPR.N8.TailPeak.ReadLow
import SPR.N8.TailPeak.Conditions

/-!
# Clearing the positive powers of the displaced point
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test

namespace Conditions

variable {P : Point} {k : Mode} (H : P.Conditions k)

include H

theorem negLow :
    ∃ i : Fin 3, ∃ b, 1 ≤ b ∧ b < P.A ∧ P.compared k i b < 0 := by
  obtain ⟨i,b,hb,ha,h⟩ := H.necessary
  refine ⟨i,b,hb,ha,?_⟩
  let z := probe P.A P.e
  have hp : 0 < z := zero_lt_one.trans P.h1
  have hx : 0 < z-1 := sub_pos.mpr P.h1
  change 6*U k P.A*(z-1)*(z+P.ℓ)*zed z^i.val <
    25*P.e*zed z^2*(rate k P.A z/z^2)*(z-b)*P.cap (4-i.val) b (b-1) at h
  unfold compared
  change 6*U k P.A*(z+P.ℓ)*(z-1)*z^4-
    25*P.e*rate k P.A z*(z-b)*P.cap (4-(i.val:ℝ)) b (b-1)*(z-1)^(2-i.val)*z^i.val < 0
  apply neg_of_mul_neg_left _ (pow_pos hx i.val).le
  refine lt_of_eq_of_lt ?_ (mul_neg_of_neg_of_pos (sub_neg.mpr h) (pow_pos hp (4+i.val)))
  unfold zed
  fin_cases i <;> norm_num [div_pow] <;> field_simp
  all_goals field_simp

end Conditions

end Point

end
end SPR.N8.TailPeak
