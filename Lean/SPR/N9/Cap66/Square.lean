import SPR.N9.Cap66.Beta

/-!
# A single square for every nonnegative value of the rescaled price
-/
namespace SPR.N9.Cap66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
variable {G : Gaps} (S : Model G)

theorem beta_lt {r v : ℝ} (hr : 7/20 < r) (hu : r < 1) (hv : 7/6 ≤ v) :
    β r v < 1 := by
  have hp : 0 < v := by linarith only [hv]
  have hq : 0 < r := by linarith only [hr]
  exact pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).mpr (by linarith only [hu]))
    (by decide : (4:ℕ) ≠ 0)

theorem envelope {r v b : ℝ} (hr : 7/20 < r) (hu : r < 1) (hv : 7/6 ≤ v)
    (hb : 0 ≤ b) : β r v*(2+b)^2-b^2 ≤ room r v+2*b := by
  rcases le_or_gt (β r v) (1/2) with h|h
  · linarith only [slope hr hu hv,mul_le_mul_of_nonneg_right h hb,
      mul_le_mul_of_nonneg_right h (sq_nonneg b),sq_nonneg b]
  have hp : 0 < v := by linarith only [hv]
  have he : 5-4*r ≤ v := by
    by_contra! ht
    have hq : 0 < r := by linarith only [hr]
    have hj : (v+2*r/3)/(1+v) ≤ 5/6 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold β at h
    linarith only [h,pow_le_pow_left₀ (by positivity) hj 4]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (beta_lt hr hu hv))
  linarith only [plateau hr hu hv he,sq_nonneg ((1-β r v)*(b+2)-1)]

end
end SPR.N9.Cap66
