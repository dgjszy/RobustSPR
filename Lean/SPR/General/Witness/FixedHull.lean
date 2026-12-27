import SPR.General.Witness.OpenAxis
import SPR.General.Witness.Pin

/-!
# The four compact corner curves for the given raw box

If the convex hull of the four curves misses the origin, strict separation
works on every frequency of the original box, endpoints included. No new
box or extra slack in the coefficient intervals is used here.
-/

namespace SPR.General.Witness

open Polynomial WideBoxes Set RadiusBound

variable {n : ℕ} {K : RawBox n}

noncomputable section

/-- Four continuous arcs, each retaining the two compactified endpoints. -/
def cornerRows (K : RawBox n) : Set (RowSpace n) :=
  ⋃ i : Fin 4, compactRow (n := n) (K.corner i) '' Icc (0 : ℝ) 1

private theorem compact_corners : IsCompact (cornerRows K) := by
  apply isCompact_iUnion
  intro i
  apply isCompact_Icc.image
  apply continuous_pi
  intro j
  simp only [compactRow]
  fun_prop

theorem corners_suffice (hs : K.Stable) (b : RowSpace n)
    (h : ∀ r ∈ cornerRows K, 0 < rowDot r b) : K.Solved := by
  have hv (i : Fin 4) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      0 < rowDot (compactRow (K.corner i) x) b :=
    h _ (mem_iUnion.mpr ⟨i, x, hx, rfl⟩)
  have hz := hv 0 0 ⟨le_rfl, zero_le_one⟩
  have ht := hv 0 1 ⟨zero_le_one, le_rfl⟩
  have ha := K.corner_contains ((0 : Fin 4) : ℕ)
  rw [rowDot_compactRow_zero] at hz
  rw [rowDot_compactRow_one ha.1.le] at ht
  have h0 := pos_of_mul_pos_left hz (K.coeff_pos ha 0).le
  have h1 := pos_of_mul_pos_left ht (K.coeff_pos ha (Fin.last n)).le
  refine ⟨_, K.solution_of_rows hs b ?_⟩
  rintro _ ⟨⟨q, x⟩, ⟨hq, hx⟩, rfl⟩
  change x ∈ Icc (0 : ℝ) 1 at hx
  have hq' := K.contains_polynomial q (fun i ↦ ⟨hq.1 i, hq.2 i⟩)
  change 0 < rowDot (compactRow (polynomial q) x) b
  rcases eq_or_lt_of_le hx.1 with hx₀ | hx₀
  · rw [← hx₀, rowDot_compactRow_zero]
    exact mul_pos h0 (K.coeff_pos hq' 0)
  rcases lt_or_eq_of_le hx.2 with hx₁ | hx₁
  · obtain ⟨w, hw, he⟩ := Loss.physical_point ⟨hx₀, hx₁⟩
    have he' : |w| ^ 2 / (1 + |w| ^ 2) = x := by rwa [sq_abs]
    have hw' := abs_pos.mpr (sq_pos_iff.mp hw)
    obtain ⟨i, hi, hj⟩ := RawBox.quadrant (numeratorPoly b) hw'
    have hmin := K.corner_minimizes hq' hw' hi hj
    have hcorner := hv i x hx
    rw [← he', rowDot_at_frequency (K.corner_contains i).1.le] at hcorner
    rw [← he', rowDot_at_frequency hq'.1.le]
    exact hcorner.trans_le (div_le_div_of_nonneg_right hmin (by positivity))
  · rw [hx₁, rowDot_compactRow_one hq'.1.le]
    exact mul_pos h1 (K.coeff_pos hq' (Fin.last n))

/-- Separation on the four curves, with the constant and leading tests
entirely internal to the argument. -/
theorem zero_hull (hs : K.Stable) (hf : ¬ K.Solved) :
    (0 : RowSpace n) ∈ convexHull ℝ (cornerRows K) := by
  by_contra h
  obtain ⟨f, d, hd, hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (cornerRows K))
    (isCompact_convexHull_of_isCompact compact_corners).isClosed h
  apply hf
  apply corners_suffice hs (fun i ↦ f (Pi.single i 1))
  intro r hr
  rw [← functional_coordinates]
  exact (by simpa using hd : 0 < d).trans (hsep r (subset_convexHull ℝ _ hr))

end
end SPR.General.Witness
