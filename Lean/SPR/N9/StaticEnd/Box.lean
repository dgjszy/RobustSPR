import SPR.N9.StaticEnd.Nine
import SPR.N9.Shift.Invert
import SPR.General.RowDuality

/-!
# An obstruction involving only the box axes and nine contacts

The reversed test uses both quartics reflected at four. Positivity at
the missing end follows from exact degree and strictness at finite
frequencies via the general compact-row theorem.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial Shift SPR.General SPR.General.Loss SPR.General.RadiusBound
open Bands SPR.N8.View

/-- Only the true endpoint polynomials are matched to the box.
The weak roots, weak pair and marks need no realization or dual weights. -/
def matchesBox (K : Box 9) (D : Data) (rev : Bool) :=
  D.A = if rev then (fun e u => (edge K (!e) u).reflect 4) else edge K

variable {D : Data} {K : Box 9} {b : ℝ[X]} {rev : Bool}

theorem test_at (hs : K.Stable)
    (h : ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w)
    (e o : Bool) {t : ℝ} (ht : 0 < t) :
    0 < (edge K false e).eval t * (evenAxis b).eval t +
      t * (edge K true o).eval t * (oddAxis b).eval t := by
  have hm := corner_mem K e o
  have hp := (Segment.frequencySPR_iff_pairing_pos (hs _ hm)).mp (h _ hm) (Real.sqrt t)
  rw [pairing_axes, Real.sq_sqrt ht.le, corner_even, corner_odd] at hp
  linarith only [hp]

theorem reversed_at (hs : K.Stable) (hd : b.natDegree = 9)
    (h : ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w)
    (e o : Bool) {t : ℝ} (ht : 0 < t) :
    0 < ((edge K true e).reflect 4).eval t * ((oddAxis b).reflect 4).eval t +
      t * ((edge K false o).reflect 4).eval t * ((evenAxis b).reflect 4).eval t := by
  have he : (evenAxis b).natDegree ≤ 4 := evenAxis_degree_le hd.le
  have ho : (oddAxis b).natDegree ≤ 4 := oddAxis_degree_le hd.le
  have hi := inv_pos.mpr ht
  have hr {f : ℝ[X]} (hf : f.natDegree ≤ 4) :
      (f.reflect 4).eval t = t ^ 4 * f.eval t⁻¹ := by
    simpa only [inv_inv] using reflected hf hi
  rw [hr (edge_degree hs _ _).le, hr ho, hr (edge_degree hs _ _).le, hr he]
  have hp := mul_pos (pow_pos ht 9) (test_at hs h o e hi)
  convert hp using 1
  field_simp
  ring

/-- The implication back to failure needs only the matched true axes.
In particular the weak pair need not be traced to a compact support. -/
theorem impossible (h : D.Valid) (hn : Nine D) (hs : K.Stable)
    (he : matchesBox K D rev) : ¬ K.HasSPR := by
  intro hg
  obtain ⟨b,hd,h₀,h₉,hb⟩ :=
    Box.exists_numerator_of_strictRows hs (Box.strictRows_of_hasSPR hs hg)
  have hh : (evenAxis b).natDegree ≤ 4 := evenAxis_degree_le hd.le
  have ho : (oddAxis b).natDegree ≤ 4 := oddAxis_degree_le hd.le
  unfold matchesBox at he
  cases rev
  · have h₁ : 0 < (evenAxis b).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_evenAxis]
      simpa using h₀
    apply h₁.not_ge
    apply barrier h hn hh ho
    intro i t ht
    rw [accepts, he]
    exact (test_at hs hb _ _ ht).le
  · have h₁ : 0 < ((oddAxis b).reflect 4).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_reflect, show revAt 4 0 = 4 by rfl, coeff_oddAxis]
      norm_num
      exact h₉
    apply h₁.not_ge
    apply barrier h hn (ev_degree true ho) (ev_degree true hh)
    intro i t ht
    rw [accepts, he]
    exact (reversed_at hs hd hb _ _ ht).le

end
end SPR.N9.StaticEnd
