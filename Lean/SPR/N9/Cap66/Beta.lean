import SPR.N9.Cap66.Slice

/-!
# Two estimates for one fourth power, with or without a surcharge
-/
namespace SPR.N9.Cap66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
variable {G : Gaps} (S : Model G)

def β (r v : ℝ) := ((v+2*r/3)/(1+v))^4
def excess (r v : ℝ) := min r (21/25)-1/v
def toll (r v : ℝ) := 4*r/3*max 0 (excess r v)
def room (r v : ℝ) := 16*r*v/9-toll r v

theorem choose_paid (r v : ℝ) : ∃ b : Bool, max 0 (excess r v) =
    if b then excess r v else 0 := by
  rcases le_total 0 (excess r v) with h|h
  · exact ⟨true,max_eq_right h⟩
  · exact ⟨false,max_eq_left h⟩

theorem slope {r v : ℝ} (hr : 7/20 < r) (hu : r < 1) (hv : 7/6 ≤ v) :
    4*β r v ≤ room r v := by
  obtain ⟨b,hb⟩ := choose_paid r v
  have h := all_price false b hr hu hv (by simp)
  have hp : 0 < v := by linarith only [hv]
  rw [room,toll,hb,β]
  unfold excess
  cases b <;> norm_num [checkPrice,Cross.Cone.N] at h ⊢ <;> field_simp
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h]
  linarith only [h]

theorem plateau {r v : ℝ} (hr : 7/20 < r) (hu : r < 1) (hv : 7/6 ≤ v)
    (he : 5-4*r ≤ v) : 1 ≤ room r v*(1-β r v) := by
  obtain ⟨b,hb⟩ := choose_paid r v
  have h := all_price true b hr hu hv (fun _ => he)
  have hp : 0 < v := by linarith only [hv]
  rw [room,toll,hb,β]
  unfold excess
  cases b <;> norm_num [checkPrice,Cross.Cone.N] at h ⊢ <;> field_simp
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h]
  linarith only [h]

end
end SPR.N9.Cap66
