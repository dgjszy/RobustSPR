import SPR.N8.TestPolynomial

/-!
# Strict readings at true band endpoints

The nonvanishing axis has the same strict sign at both endpoints.
On the vanishing axis, the opposite endpoint is separated by the physical
width. These two facts give the five root readings without sampling
weak roots or assuming any order for an unselected contact.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

private theorem opposite_end_at_zero {f : Bool → ℝ} {u : Bool}
    (h : f false < f true) (hz : f u = 0) :
    f true * f false = 0 ∧ Signed u (f true + f false) := by
  cases u
  · rw [hz] at h ⊢
    exact ⟨mul_zero _, by rw [add_zero]; exact h⟩
  · rw [hz] at h ⊢
    exact ⟨zero_mul _, by rw [zero_add]; exact h⟩

variable {K : Box 8} (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  (j : Fin 7) (u : Bool)

include hs hf

/-- Read both T polynomials, the selected U and the symmetric comparison
at a true even root. -/
theorem even_band_readings (hj : j.val % 2 = 0) :
    let x := bandPoint hs j u
    let b := numeratorPoly D.weak
    (∀ o, Signed u (((Test.even o).poly K b).eval x)) ∧
      Signed (quadrantEvenNegative j) (((Test.odd u).poly K b).eval x) ∧
      Signed (u != quadrantEvenNegative j) ((Test.both.poly K b).eval x) := by
  let x := bandPoint hs j u
  have hx := bandPoint_pos hs j u
  have hz := bandPoint_values hs j u false
  simp only [if_pos hj] at hz
  have hlt : (evenEnd K false).eval x < (evenEnd K true).eval x := by
    apply sub_pos.mp
    rw [eval_evenEnd_sub_evenEnd]
    exact (parity_widths_pos hs hf hx).1
  obtain ⟨hprod, hsum⟩ := opposite_end_at_zero
    (f := fun v ↦ (evenEnd K v).eval x) hlt hz.1
  have hQ (o : Bool) := (strict_product_at_root hs hf D x hx u o).1 hz.1
  have hU := Signed.pos_mul (hQ true) hz.2
  simp only [Test.poly, evenComparison, oddComparison, symmetricComparison, eval_add, eval_mul]
  refine ⟨fun o ↦ ?_, ?_, ?_⟩
  · rw [mul_assoc _ ((evenEnd K true).eval _), hprod, mul_zero, zero_add]
    exact Signed.pos_mul (hQ o) hsum
  · rw [hz.1, mul_zero, zero_mul, add_zero]
    exact hU
  · rw [mul_assoc _ ((evenEnd K true).eval _), hprod, mul_zero, zero_mul, zero_add,
      mul_comm _ ((evenEnd K true).eval _ + _)]
    exact hsum.mul hU

/-- The odd-band version uses the two full odd widths and the sign of
the complementary even end. -/
theorem odd_band_readings (hj : j.val % 2 ≠ 0) :
    let x := bandPoint hs j u
    let b := numeratorPoly D.weak
    Signed (quadrantEvenNegative j) (((Test.even u).poly K b).eval x) ∧
      (∀ e, Signed u (((Test.odd e).poly K b).eval x)) ∧
      Signed (u != quadrantEvenNegative j) ((Test.both.poly K b).eval x) := by
  let x := bandPoint hs j u
  have hx := bandPoint_pos hs j u
  have hz := bandPoint_values hs j u false
  simp only [if_neg hj] at hz
  have hlt : (oddEnd K false).eval x < (oddEnd K true).eval x := by
    apply sub_pos.mp
    rw [eval_oddEnd_sub_oddEnd]
    exact (parity_widths_pos hs hf hx).2
  obtain ⟨hprod, hsum⟩ := opposite_end_at_zero
    (f := fun v ↦ (oddEnd K v).eval x) hlt hz.1
  have hP (e : Bool) := (strict_product_at_root hs hf D x hx u e).2 hz.1
  have hT := Signed.pos_mul (hP true) hz.2
  simp only [Test.poly, evenComparison, oddComparison, symmetricComparison, eval_add, eval_mul]
  refine ⟨?_, fun e ↦ ?_, ?_⟩
  · rw [hz.1, mul_zero, zero_mul, add_zero]
    exact hT
  · rw [mul_assoc _ ((oddEnd K true).eval _), hprod, mul_zero, zero_add]
    exact Signed.pos_mul (hP e) hsum
  · rw [mul_assoc _ ((oddEnd K true).eval _), hprod, mul_zero, zero_mul, add_zero,
      mul_comm _ ((oddEnd K true).eval _ + _)]
    exact hsum.mul hT

/-- Soundness of every defined root entry of the sign table. -/
theorem Test.root_read (t : Test) {v : Bool} (hc : t.atRoot j u = some v) :
    Signed v ((t.poly K (numeratorPoly D.weak)).eval (bandPoint hs j u)) := by
  by_cases hj : j.val % 2 = 0
  · obtain ⟨hT, hU, hL⟩ := even_band_readings hs hf D j u hj
    cases t with
    | even o => simp only [Test.atRoot, if_pos hj] at hc; cases hc; exact hT o
    | odd e =>
      simp only [Test.atRoot, if_pos hj] at hc
      split at hc
      · subst e; cases hc; exact hU
      · contradiction
    | both => cases hc; exact hL
  · obtain ⟨hT, hU, hL⟩ := odd_band_readings hs hf D j u hj
    cases t with
    | even o =>
      simp only [Test.atRoot, if_neg hj] at hc
      split at hc
      · subst o; cases hc; exact hT
      · contradiction
    | odd e => simp only [Test.atRoot, if_neg hj] at hc; cases hc; exact hU e
    | both => cases hc; exact hL

end
end SPR.N8
