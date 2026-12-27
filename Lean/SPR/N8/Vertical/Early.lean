import SPR.N8.Vertical.Charges

/-!
# The two early bounds on the first pair
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Twin

namespace Sheets

variable {S Q : ℝ[X]} (P : Sheets S Q)

variable (h : Early P.toLayout Q)

theorem late_ratio :
    (P.L.val P.b / P.L.val P.a) * (P.M.val P.b / P.M.val P.a) <
      P.L.val P.b / P.L.val P.a * (P.b / P.a) := by
  obtain ⟨ha,h₁⟩ := P.both P.ap P.qa
  obtain ⟨hb,_⟩ := P.both P.bp P.qb
  apply mul_lt_mul_of_pos_left _ (div_pos hb ha)
  rw [div_lt_div_iff₀ h₁ P.ap]
  have he := (mul_lt_mul_of_pos_right P.ab P.bp).trans
    ((pow_two P.b).symm.trans_lt P.late_radius)
  unfold Pair.val quad
  linarith only [mul_pos (sub_pos.mpr he) (sub_pos.mpr P.ab)]

include h

theorem early_radius : P.L.p < P.a * P.b := by
  obtain ⟨ha,h₁⟩ := P.both P.ap P.qa
  obtain ⟨hb,h₂⟩ := P.both P.bp P.qb
  have ht : (P.u-P.b)/(P.u-P.a) < 1 :=
    (div_lt_one (sub_pos.mpr (P.ab.trans P.bu))).mpr (sub_lt_sub_left P.ab _)
  have hc := ((P.charge h).trans_lt (mul_lt_of_lt_one_right
    (mul_pos (div_pos hb ha) (div_pos h₂ h₁)) ht)).trans P.late_ratio
  rw [pow_two,mul_lt_mul_iff_left₀ (div_pos P.bp P.ap),div_lt_div_iff₀ P.ap ha] at hc
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr P.ab.le)
  unfold Pair.val quad at hc
  linarith only [hc]

theorem strong (hm : P.b < P.M.m) :
    (P.b / P.a) ^ 2 <
      P.L.val P.b / P.L.val P.a * ((P.u - P.b) / (P.u - P.a)) := by
  obtain ⟨ha,h₁⟩ := P.both P.ap P.qa
  obtain ⟨hb,_⟩ := P.both P.bp P.qb
  have ht : P.M.val P.b/P.M.val P.a < 1 := by
    rw [div_lt_one h₁]
    unfold Pair.val quad
    linarith only [mul_pos (sub_pos.mpr P.ab)
      (show 0 < 2*P.M.m-P.a-P.b by linarith only [P.ab,hm])]
  exact (P.charge h).trans_lt (mul_lt_mul_of_pos_right
    (mul_lt_of_lt_one_right (div_pos hb ha) ht)
    (div_pos (sub_pos.mpr P.bu) (sub_pos.mpr (P.ab.trans P.bu))))

theorem disk (hm : P.b < P.M.m) : (P.a + P.b) * P.L.p < 2 * P.a * P.b * P.L.m := by
  have ha := (P.both P.ap P.qa).1
  have hb := (P.both P.bp P.qb).1
  have ht : (P.u-P.b)/(P.u-P.a) < 1 :=
    (div_lt_one (sub_pos.mpr (P.ab.trans P.bu))).mpr (sub_lt_sub_left P.ab _)
  have hc := (P.strong h hm).trans (mul_lt_of_lt_one_right (div_pos hb ha) ht)
  rw [div_pow,div_lt_div_iff₀ (sq_pos_of_pos P.ap) ha] at hc
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr P.ab.le)
  unfold Pair.val quad at hc
  linarith only [hc]

end Sheets

end
end SPR.N8.Vertical
