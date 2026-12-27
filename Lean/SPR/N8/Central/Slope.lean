import SPR.N8.Central.Center
import SPR.N8.Central.Odd
import SPR.N8.Central.Earlier

/-!
# The required rise just to the right of the first pair

Use the lower bound at d to control g(e), then the same upper secant
estimate at s. The mass is never divided by a difference of roots.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle Chord

namespace Data

variable (A : Data)

theorem slope {t : ℝ} (ht : A.s ≤ t) (hd : t ≤ A.d) :
    A.g t - A.g A.e ≤ (t - A.e) * (1 - A.p * A.s / (A.u * t)) := by
  have hp := A.sp.trans_le ht
  refine (A.earlier A.ep (A.es.trans_le ht) hd).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr (A.es.trans_le ht)).le
  apply sub_le_sub_left
  refine le_trans ?_ (div_le_div_of_nonneg_right A.mass_short (mul_pos A.ep hp).le)
  have he := A.ep
  have hu := A.up
  field_simp
  exact le_rfl

theorem simple (hs : spread A.toLayout) :
    (A.d - A.e) * (A.d - A.p) * ((A.d - A.s) / (A.d - A.u)) < A.d * A.g A.d := by
  have h₁ := sub_pos.mpr A.ed
  have h₂ := sub_pos.mpr (A.pe.trans_lt A.ed)
  have h₃ := sub_pos.mpr A.sd
  have h₄ := sub_pos.mpr A.ud
  refine lt_of_le_of_lt ?_ (A.center_lower hs)
  exact le_mul_of_one_le_right (by positivity)
    ((one_le_div (sub_pos.mpr A.vd)).mpr (sub_le_sub_left A.iv.le _))

theorem rise_e (hs : spread A.toLayout) :
    (A.d - A.e) * ((A.u - A.s) / (A.d - A.u)) * (1 - A.p / A.u) < A.g A.e := by
  have hd := A.dp
  have hu := A.up
  have h₁ := sub_pos.mpr A.ud
  have ht := A.slope A.sd.le le_rfl
  have he := A.simple hs
  field_simp at ht he ⊢
  apply lt_of_mul_lt_mul_right _ hd.le
  linarith only [mul_le_mul_of_nonneg_right ht h₁.le,mul_lt_mul_of_pos_right he hu]

theorem rise_short (hs : spread A.toLayout) :
    (A.u - A.s) * (1 - A.p / A.u) < A.g A.e := by
  have ht := A.pe.trans_lt (A.ea.trans A.au)
  have hc := sub_pos.mpr ((div_lt_one A.up).mpr ht)
  refine lt_trans ?_ (A.rise_e hs)
  apply mul_lt_mul_of_pos_right _ hc
  rw [← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr A.ud),mul_comm (A.d-A.e)]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (A.ea.trans A.au) A.d) (sub_pos.mpr A.su)

end Data

end
end SPR.N8.Central
