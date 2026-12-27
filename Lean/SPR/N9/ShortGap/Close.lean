import SPR.N9.ShortGap.Peak
import SPR.N9.ShortGap.Table

/-!
# Closure of all three independent parameters
-/

namespace SPR.N9.ShortGap

noncomputable section


open SPR.N8 SPR.N8.Stack SPR.N8.Certificate.Grid
open SPR.N8.Stack.Test (vl vh rl rh ql qh bl bh mh)
open SPR.N8.Horizontal.Test (l1 l2 l3 l4 h1 h2 h3 h4 val Exact exact_val below above)

theorem rejected {F : Scale} (hf : Trial F) (i : ℕ) (b : Cell)
    (h : In (coordinates F) b) : ok i b = false := by
  unfold ok
  cases he : valid b with
  | false => rfl
  | true =>
    simp only [valid,decide_eq_true_eq] at he
    obtain ⟨p₀,p₁,p₂⟩ := he
    have ht : Inside F b := by
      refine ⟨hf,h,?_⟩
      intro j hj
      interval_cases j <;> assumption
    rw [Bool.true_and]
    match i with
    | 3 => exact ht.start
    | 4 => exact ht.order
    | 5 => exact ht.gpos
    | 6 => exact ht.total
    | 7 => exact ht.test ht.highA
    | j+8 =>
      dsimp only
      split
      · cases hc : charge b j with
        | false => rfl
        | true => exact (Bool.true_and _).trans (ht.width_ok hc)
      cases hc : charge b (j-4) with
      | false => rfl
      | true => exact (Bool.true_and _).trans (ht.peak_ok hc)
    | 0 | 1 | 2 => rfl

theorem start {F : Scale} (hf : Trial F) : In (coordinates F) initial := by
  have unit {x : ℝ} (hx : 0 < x) (ht : x < 1) : Span.Has ⟨0,1,1⟩ x :=
    ⟨⟨hx.le,by simp [Span.lo,hx.le]⟩,⟨hx.le,by simp [Span.hi,ht.le]⟩⟩
  intro i
  match i with
  | 0 =>
    refine ⟨⟨F.ap.le,?_⟩,⟨F.ap.le,?_⟩⟩
    · norm_num [coordinates,initial,Span.lo]
      linarith only [hf.first]
    · norm_num [coordinates,initial,Span.hi]
      linarith only [F.at']
  | 1 => exact unit F.kp F.kt
  | _+2 => exact unit F.sp F.st


/-- The short gap cannot occur at the seven marked readings. -/
theorem impossible {F : Scale} (hf : Trial F) : False :=
  tree _ (rejected hf) (start hf)
end
end SPR.N9.ShortGap

