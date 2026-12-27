import SPR.N9.StaticEnd.Sign

/-!
# Nine weak tests already preclude a positive constant

The only order information required is on the nine positive nodes.
This is the reverse implication of a static obstruction criterion.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial Bands Shift SPR.General.Loss
variable {D : Data} {E O : ℝ[X]}

theorem degree (h : D.Valid) (he : E.natDegree ≤ 4) (ho : O.natDegree ≤ 4) :
    (det D E O).natDegree ≤ 8 := by
  unfold det
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    have hv := (natDegree_mul_le (p := (X : ℝ[X])) (q := D.P false))
    rw [natDegree_X] at hv
    have := h.lo
    omega
  · exact natDegree_mul_le.trans (Nat.add_le_add h.hi he)

theorem at_zero (h : D.Valid) (he : 0 < E.eval 0) : (det D E O).eval 0 < 0 := by
  simp only [det, eval_sub, eval_mul, eval_X, zero_mul, zero_sub, neg_lt_zero]
  apply mul_pos _ he
  rw [h.hi_eval]
  simp only [zero_sub]
  have h₂ := h.wpos 2 (by decide) (by decide)
  have h₄ := h.wpos 4 (by decide) (by decide)
  have h₆ := h.wpos 6 (by decide) (by decide)
  have h₈ := h.wpos 8 (by decide) (by decide)
  have hp := h.lead
  exact mul_pos hp (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (neg_neg_of_pos h₂) (neg_neg_of_pos h₄)) (neg_neg_of_pos h₆))
    (neg_neg_of_pos h₈))

def Mark (D : Data) (b : Bool) (t : ℝ) :=
  ∃ (i : ℕ) (a : Pin D i b), 1 ≤ i ∧ i ≤ 7 ∧ a.t = t

def Nine (D : Data) :=
  ∃ t : Fin 9 → ℝ, StrictMono t ∧ ∀ k, Mark D (decide (k.val % 2 = 0)) (t k)

theorem source {i : ℕ} {b : Bool} (a : Pin D i b) (hi : 1 ≤ i) (hj : i ≤ 7) :
    Mark D b a.t := ⟨i, a, hi, hj, rfl⟩

theorem barrier (h : D.Valid) (hh : Nine D) (he : E.natDegree ≤ 4) (ho : O.natDegree ≤ 4)
    (ha : ∀ i t, 0 < t → accepts D E O i t) : E.eval 0 ≤ 0 := by
  obtain ⟨t,hm,ht⟩ := hh
  have hp : 0 < t 0 := by
    obtain ⟨_,a,_,_,e⟩ := ht 0
    exact e ▸ a.pos
  have hs (k : Fin 9) : 0 ≤ (-1 : ℝ) ^ k.val * (det D E O).eval (t k) := by
    obtain ⟨i,a,h₁,h₂,e⟩ := ht k
    have hv := read_sign h a h₁ h₂ (ha i a.t a.pos)
    rw [e] at hv
    have hz : (if decide (k.val % 2 = 0) then (1 : ℝ) else -1) = (-1 : ℝ) ^ k.val := by
      fin_cases k <;> norm_num
    rwa [hz] at hv
  have hn := before_first (n := 8) hm hp (degree h he ho) hs
  exact le_of_not_gt fun hz => (at_zero (O := O) h hz).not_ge hn

end
end SPR.N9.StaticEnd
