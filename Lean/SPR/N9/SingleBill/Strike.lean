import SPR.N9.SingleBill.Crossing

/-!
# Validity of the dyadic lower bound after varying Z
-/

noncomputable section
namespace SPR.N9.SingleBill
open Dyadic SingleCalc WindowProof

theorem strike_le (q : Quote) {G w Y Z : ℝ}
    (hY : 0 ≤ Y) (hY' : Y ≤ 1) (hZ : Z ≤ 1)
    (ha : val q.a ≤ w) (hb : val q.b * (1 - Y) ≤ w * Y)
    (hr : val q.room ≤ 1) (hz : val q.z ≤ Z)
    (hA : val q.first ≤ G) (hB : val q.second * (1 - Z) ≤ G) :
    val (strike q) ≤ G * line (val q.room) Y + w * Z := by
  have hl := line_nonneg hr hY hY'
  have hw := (nn q.a).trans ha
  have hz' := hz.trans hZ
  let v := hi q.first (mulD q.second (scale - q.z))
  have one : val (price v q.z q.room q.a q.b) ≤
      max (val q.first) (val q.second * (1 - val q.z)) * line (val q.room) Y + w * val q.z := by
    refine (price_le ha hY hb hr).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hl) le_rfl)
    unfold v
    rw [large]
    exact max_le_max le_rfl (prod_lower le_rfl (diff_lower unit.le le_rfl hz'))
  unfold strike
  dsimp only
  split
  · rename_i hh
    have he : val q.first < val q.second := Dyadic.lt.mpr (Nat.blt_eq.mp hh)
    have hp := (nn q.first).trans_lt he
    have hc : val (inc q.first q.second) ≤ 1 - val q.first / val q.second := by
      apply inc_le (sub_nonneg.mpr ((div_le_one hp).mpr he.le))
      rw [sub_sub_cancel,div_mul_cancel₀ _ hp.ne']
    rw [small]
    refine le_trans (min_le_min one ?_) (envelope hz hA hB hl hw (nn q.first) he)
    refine (price_le ha hY hb hr).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hw))
    rw [large]
    exact max_le_max le_rfl hc
  rename_i hh
  have he : val q.second ≤ val q.first :=
    le_of_not_gt fun h => hh (Nat.blt_eq.mpr (Dyadic.lt.mp h))
  refine one.trans (add_le_add (mul_le_mul_of_nonneg_right (max_le hA ?_) hl)
    (mul_le_mul_of_nonneg_left hz hw))
  exact (mul_le_of_le_one_right (nn _) (sub_le_self _ (nn _))).trans (he.trans hA)

end SPR.N9.SingleBill
end
