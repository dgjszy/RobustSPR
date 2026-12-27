import SPR.N8.Tail56.Rows

/-!
# Positive coordinates for w, z and the two cost intervals
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Price

variable {z w k : ℝ}

theorem coordinates (hw : 0 < w) (hz : w < z) (hu : z < 1) :
    ∃ x y, 0 < x ∧ 0 < y ∧ last x y = z ∧ small x y = w := by
  have h₁ := sub_pos.mpr hz
  have h₂ := sub_pos.mpr hu
  let x := w/(1-z)
  let y := (z-w)/(1-z)
  have ht : total x y = 1/(1-z) := by
    unfold total x y
    field_simp
    ring
  refine ⟨x,y,div_pos hw h₂,div_pos h₁ h₂,?_,?_⟩
  · rw [last,ht]
    unfold x y
    field_simp
    ring
  · rw [small,ht]
    unfold x
    field_simp

theorem endpoints {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let z := last x y
    let w := small x y
    x / y - (x + y) = w / (z - w) - z / (1 - z) ∧
    slope false x y = 2 / (5 * w) + w / (1 - w) ∧ slope true x y = 1 / (1 - w) := by
  have hs : 0 < total x y := by unfold total; positivity
  have h : last x y-small x y = y/total x y := by
    unfold last small
    field_simp
    ring
  have hu : 1-last x y = 1/total x y := by
    unfold last
    field_simp
    unfold total
    ring
  have hw : 1-small x y = (1+y)/total x y := by
    unfold small
    field_simp
    unfold total
    ring
  dsimp only
  rw [h,hu,hw]
  simp only [slope,small,last,if_true,Bool.false_eq_true,if_false]
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem fastParam {x y : ℝ} (hk : 0 ≤ k) (hu : k < 4) :
    ∃ t, 0 ≤ t ∧ mix true x y t = k := by
  refine ⟨k/(4-k),div_nonneg hk (sub_pos.mpr hu).le,?_⟩
  simp only [mix,if_true]
  have := sub_pos.mpr hu
  field_simp
  ring

theorem slowParam {x y : ℝ} (hy : 0 < y) (hk : x / y - (x + y) ≤ k) (hu : k < 3) :
    ∃ t, 0 ≤ t ∧ mix false x y t = k := by
  let t := (k-(x/y-(x+y)))/(3-k)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hk) (sub_pos.mpr hu).le
  refine ⟨t,ht,?_⟩
  rw [mix,if_neg (by decide),div_eq_iff (by positivity)]
  unfold t
  have := sub_pos.mpr hu
  field_simp
  ring

end Price

end
end SPR.N8.Tail56
