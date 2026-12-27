import SPR.N9.Cap66.Strip

/-!
# Read the twelve tests over the whole strip
-/
namespace SPR.N9.Cap66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

theorem local_price (b : Band) (large paid : Bool) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : 0 ≤ y) : 0 ≤ strip b large paid x y := by
  let f : ℕ → ℝ := fun i => if i = 0 then x else y
  have h := cube (e := formula b large paid) (strip_check b large paid) f
    (fun i => by unfold f;split;exact hx.1;exact hy)
    (fun j hj => by interval_cases j; exact hx.2)
  have ht : 0 ≤ (N 1+y)^16*strip b large paid x y := by
    cases b <;> cases large <;> cases paid <;> exact h
  exact nonneg_of_mul_nonneg_right ht (by norm_num [N]; positivity)

theorem choose (large : Bool) {r v : ℝ}
    (hr : 7/20 < r) (hu : r < 1) (hv : 7/6 ≤ v) (hs : large → 5-4*r ≤ v) :
    ∃ b : Band, ∃ x ∈ Set.Icc (0:ℝ) 1,
      (left b : ℝ)+(size b : ℝ)*x = 600*r ∧
      fee b (600*r) = 600*min r (21/25) ∧ offset b large (600*r) ≤ 600*v := by
  rcases le_total r (21/25) with h|h
  · refine ⟨.low,(600*r-210)/294,?_,?_,?_,?_⟩
    · constructor <;> linarith
    · norm_num [left,size];ring
    · rw [min_eq_left h];rfl
    · cases large <;> norm_num [offset,N] at hs ⊢ <;> linarith
  rw [min_eq_right h]
  rcases le_total r (23/24) with h'|h'
  · refine ⟨.mid,(600*r-504)/71,?_,?_,?_,?_⟩
    · constructor <;> linarith
    · norm_num [left,size];ring
    · norm_num [fee,N]
    · cases large <;> norm_num [offset,N] at hs ⊢ <;> linarith
  refine ⟨.high,(600*r-575)/25,?_,?_,?_,?_⟩
  · constructor <;> linarith
  · norm_num [left,size];ring
  · norm_num [fee,N]
  · cases large <;> norm_num [offset,N] <;> linarith

theorem all_price (large paid : Bool) {r v : ℝ}
    (hr : 7/20 < r) (hu : r < 1) (hv : 7/6 ≤ v) (hs : large → 5-4*r ≤ v) :
    0 ≤ checkPrice large paid (600*r) (600*v) (600*min r (21/25)) := by
  obtain ⟨b,x,hx,he,hf,ho⟩ := choose large hr hu hv hs
  let y := (600*v-offset b large (600*r))/600
  have hy : 0 ≤ y := by unfold y;linarith only [ho]
  have h := local_price b large paid hx hy
  simp only [strip,N,he,hf] at h
  norm_num at h
  rw [show offset b large (600*r)+600*y=600*v by unfold y;ring] at h
  exact h

end
end SPR.N9.Cap66
