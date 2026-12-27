import SPR.General.Recovery.Finite
import SPR.General.Split.Stability

/-!
# The second gain left by the low frequency tests
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox n} {c d t : ℝ}

/-- The two opposite corners in the low band may acquire independent
positive gains. Even and odd entries within each corner stay together. -/
structure Gains (K J : RawBox n) (c d : ℝ) : Prop where
  first : 0 < c
  second : 0 < d
  minus : point J (-1) 1 = C c * point K (-1) 1
  plus : point J 1 (-1) = C d * point K 1 (-1)

theorem Gains.eq (h : Gains K J c d) (he : c = d) : Scaled K J :=
  endpoints h.first h.minus (he.symm ▸ h.plus)

private theorem separate (hn : 1 ≤ n) {p : ℕ} (hp : p ≤ 1)
    {G : Grid ℝ (n - 2) 0} (hr : G.Regular) (ha : Separated G K p)
    (h : Gains K J c d) : Separated G J p := by
  have hm (x y r : ℝ) (he : |x| ≤ 1) (ho : |y| ≤ 1) (hu : 0 < r)
      (hx : point J x y = C r * point K x y) (j : Fin (n - 2)) :
      0 < sign p j.val * (axisPoly p (point J x y)).eval (G.d j) := by
    have hi := ha.signed hn hp hr (point_mem K he ho) j
    have hs : axisPoly p (point J x y) = C r * axisPoly p (point K x y) := by
      rw [hx]
      unfold axisPoly
      split
      · exact Regular.even_scale _ _
      exact Regular.odd_scale _ _
    rw [hs,eval_mul,eval_C,mul_left_comm]
    exact mul_pos hu hi
  intro j
  have h₁ := hm (-1) 1 c (by norm_num) (by norm_num) h.first h.minus j
  have h₂ := hm 1 (-1) d (by norm_num) (by norm_num) h.second h.plus j
  rw [point_eval hn hp] at h₁ h₂
  rcases eq_or_eq_neg_of_abs_eq (abs_sign p j.val) with he | he <;>
    unfold gap <;> rw [he] at h₁ h₂ ⊢ <;> by_cases hh : p = 0 <;>
    simp only [hh,if_true,if_false] at h₁ h₂ <;> linarith only [h₁,h₂]

/-- In particular, these independent gains cannot destroy stability. -/
theorem Gains.stable (hn : 2 ≤ n) (hs : K.Stable) (h : Gains K J c d) : J.Stable := by
  have hp : 1 ≤ n := by omega
  obtain ⟨s,hs',hm,hg⟩ := rational_cuts hp hs
  let G : Grid ℝ (n - 2) 0 := ⟨fun i ↦ s i,0,0⟩
  have hr : G.Regular := by
    refine ⟨fun i ↦ ?_,fun i j h ↦ ?_,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
    · dsimp [G]; exact_mod_cast hs' i
    dsimp [G]; exact_mod_cast hm h
  exact stable_of_separated hn hr
    (separate hp (by decide) hr (hg 0 0 0 0 (by decide)) h)
    (separate hp (by decide) hr (hg 0 0 0 1 (by decide)) h)

/-- Low observations force the two gains, with no hypothesis on J. -/
theorem identify (hn : 1 ≤ n) (hs : K.Stable) {x : Fin n → ℝ}
    (hx : Function.Injective x) (hp : ∀ i, 0 < x i ∧ Region K (x i) 1)
    (h : ∀ i, Same K J (x i)) : ∃ c d, Gains K J c d := by
  obtain ⟨c,hc,he⟩ := facing hn hs hx hp h (Or.inl (rfl : (1 : ℝ) = 1))
  obtain ⟨d,hd,ho⟩ := facing hn hs hx hp h (Or.inr (rfl : (-1 : ℝ) = -1))
  rw [neg_neg] at ho
  exact ⟨c,d,hc,hd,he,ho⟩

end
end SPR.General.Recovery
