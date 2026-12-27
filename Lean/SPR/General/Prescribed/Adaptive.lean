import SPR.General.Prescribed.Interval
import SPR.General.Adjacent.Criterion

/-!
# An adaptive real factor for two adjacent moving powers

The common Euler polynomial D has negative constant and positive top.
At any positive root r, X D /(X-r) solves the product problem away
from the two ends. A compact correction at the two ends recovers
strict positivity and the full numerator degree.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes Essential Set FixedFactor Filter

noncomputable section

variable {n : ℕ} {K : RawBox n} {D : ℝ[X]} {r : ℝ}

/-- A punctured-axis test for a product with vanishing endpoint entries. -/
theorem open_axis (hn : 0 < n) (hs : K.Stable) (hr : 0 < r) {f : ℝ[X]}
    (hd : f.natDegree ≤ n) (hz : f.coeff 0 = 0)
    (hp : ∀ a, K.Contains a → ∀ w : ℝ, 0 < w ^ 2 →
      0 < Segment.pairing ((X + C r) * a) f w) :
    r ∈ domain K := by
  let g := X + C r
  have hg := factor_stable hr
  have he : g.natDegree = 1 := natDegree_X_add_C _
  let m := n + g.natDegree
  have hlt : f.natDegree < m := by unfold m; omega
  let d : RowSpace m := fun _ ↦ 1
  have hh (u) (hu : u ∈ tests K g) :
      0 ≤ rowDot u (vec m f) ∧ (rowDot u (vec m f) = 0 → 0 < rowDot u d) := by
    obtain ⟨⟨q, x⟩, ⟨hq, hx⟩, rfl⟩ := hu
    have ha := K.contains_polynomial q (fun i ↦ ⟨hq.1 i, hq.2 i⟩)
    have hm := degree ha hg
    dsimp only
    change x ∈ Icc (0 : ℝ) 1 at hx
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, rowDot_compactRow_zero, rowDot_compactRow_zero]
      have h0 : 0 < (g * numeratorPoly q).coeff 0 := by
        simpa [g] using mul_pos hr (K.coeff_pos ha 0)
      change 0 ≤ f.coeff 0 * _ ∧ (_ → 0 < 1 * (g * numeratorPoly q).coeff 0)
      exact ⟨by rw [hz, zero_mul], fun _ ↦ (one_mul _).trans_gt h0⟩
    rcases hx.2.eq_or_lt with h' | h'
    · rw [h', rowDot_compactRow_one hm.le, rowDot_compactRow_one hm.le]
      have ht : 0 < (g * numeratorPoly q).coeff m := by
        rw [show m = _ from hm.symm, coeff_natDegree, leadingCoeff_mul,
          show g = X + C r from rfl, leadingCoeff_X_add_C, one_mul]
        exact lead ha
      change 0 ≤ f.coeff m * _ ∧ (_ → 0 < 1 * (g * numeratorPoly q).coeff m)
      simp [coeff_eq_zero_of_natDegree_lt hlt, ht]
    · obtain ⟨w, hw, rfl⟩ := Loss.physical_point ⟨h, h'⟩
      rw [rowDot_at_frequency hm.le, from_vec hlt.le]
      have ht := div_pos (hp _ ha w hw) (show 0 < (1+w^2)^m by positivity)
      exact ⟨ht.le, fun h ↦ (ht.ne' h).elim⟩
  obtain ⟨_, _, hw⟩ := RawBox.correct_compact (compact K g) _ _ hh
  exact ⟨hr, (row_criterion hn hs hg).mpr ⟨_, hw⟩⟩

theorem root (h : Adjacent.Direction K D) (hn : 0 < n) :
    ∃ r : ℝ, 0 < r ∧ D.eval r = 0 := by
  have hd := h.degree.antisymm (le_natDegree_of_ne_zero h.top.ne')
  have hdeg := natDegree_pos_iff_degree_pos.mp (hd.trans_gt hn)
  have hl : 0 ≤ D.leadingCoeff := by rw [leadingCoeff, hd]; exact h.top.le
  have h₀ : D.eval 0 < 0 := by rw [← coeff_zero_eq_eval_zero]; exact h.origin
  obtain ⟨x, hx, hp⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((D.tendsto_atTop_of_leadingCoeff_nonneg hdeg hl).eventually_gt_atTop 0)).exists
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hx.le D.continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (D.eval 0) (D.eval x) from ⟨h₀.le, hp.le⟩)
  exact ⟨r, hr.1.lt_of_ne (by rintro rfl; exact h₀.ne he), he⟩

theorem adaptive (hs : K.Stable) (hn : 0 < n) (h : Adjacent.Direction K D)
    (hr : 0 < r) (hz : D.eval r = 0) : r ∈ domain K := by
  obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr (show D.IsRoot r from hz)
  have hd := h.degree
  have hu' : (X * u).natDegree ≤ n := by
    by_cases h' : u = 0
    · simp [h']
    rw [hu, natDegree_mul (X_sub_C_ne_zero _) h', natDegree_X_sub_C] at hd
    rw [natDegree_mul X_ne_zero h', natDegree_X]
    exact hd
  apply open_axis hn hs hr hu' (by simp)
  intro a ha w hw
  rw [← factor_pair, show (C r - X) * (X * u) = -(X * D) by rw [hu]; ring]
  have ht : Segment.pairing a (-(X * D)) w = Segment.pairing (X * a) D w := by
    simp [Segment.pairing, Segment.value, Complex.mul_re, Complex.mul_im]
    ring
  rw [ht]
  exact h.positive a ha w hw

/-- The factor is chosen from the box, independently of a and w. -/
theorem adjacent (hs : K.Stable) {j : ℕ} (hl : 1 ≤ j) (hu : j + 1 < n)
    (hk : ∀ i, (i : Fin (n + 1)).val ≠ j → i.val ≠ j + 1 → K.lower i = K.upper i) :
    (domain K).Nonempty := by
  obtain ⟨D, h⟩ := Adjacent.direction_of_pair hs hl hu hk
  obtain ⟨r, hr, hz⟩ := root h (by omega)
  exact ⟨r, adaptive hs (by omega) h hr hz⟩

end

end SPR.General.Prescribed
