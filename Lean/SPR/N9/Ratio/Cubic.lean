import Mathlib.Topology.Algebra.Order.Polynomial
import SPR.N9.Ratio.Bounds

/-!
# Two chord tests on a cubic

For a nonnegative cubic P both P/t and P/t² have a single valley on
the positive axis. The two proofs only need the outer coefficients.
-/

namespace SPR.N9.Ratio

open Polynomial Filter

variable {p : ℝ[X]} {a b c d x y : ℝ}

theorem Sheet.outer (h : Sheet p 3) : 0 ≤ p.coeff 0 ∧ 0 ≤ p.coeff 3 := by
  refine ⟨by rw [coeff_zero_eq_eval_zero]; exact h.nonneg 0 le_rfl,?_⟩
  by_contra! he
  have hd := h.degree.antisymm (le_natDegree_of_ne_zero he.ne)
  have hp : 0 < p.degree := by
    rw [degree_eq_natDegree (show p ≠ 0 by intro hz; simp [hz] at he),hd]
    norm_num
  have hl : p.leadingCoeff ≤ 0 := by rw [leadingCoeff,hd]; exact he.le
  obtain ⟨t,ht,hn⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((p.tendsto_atBot_of_leadingCoeff_nonpos hp hl).eventually_lt_atBot 0)).exists
  exact hn.not_ge (h.nonneg _ ht.le)

theorem Sheet.cubic (h : Sheet p 3) (t : ℝ) :
    p.eval t = p.coeff 0 + p.coeff 1 * t + p.coeff 2 * t ^ 2 + p.coeff 3 * t ^ 3 := by
  rw [eval_eq_sum_range' (show p.natDegree < 4 from Nat.lt_succ_of_le h.degree)]
  simp [Finset.sum_range_succ]

theorem Sheet.chord (h : Sheet p 3) (a b : ℝ) :
    a * p.eval b - b * p.eval a =
      (b - a) * (a * b) * (p.coeff 2 + (a + b) * p.coeff 3) - (b - a) * p.coeff 0 := by
  rw [h.cubic a,h.cubic b]
  ring

theorem Sheet.chord_sq (h : Sheet p 3) (a b : ℝ) :
    a ^ 2 * p.eval b - b ^ 2 * p.eval a =
      (b - a) * ((a * b) ^ 2 * p.coeff 3 - (a * b) * p.coeff 1 - (a + b) * p.coeff 0) := by
  rw [h.cubic a,h.cubic b]
  ring

theorem Sheet.transfer (h : Sheet p 3) (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hcd : c < d) (hac : a ≤ c) (hbd : b ≤ d)
    (he : b * p.eval a < a * p.eval b) : d * p.eval c < c * p.eval d := by
  have hb := ha.trans hab
  have he' : p.coeff 0 < a * b * (p.coeff 2 + (a + b) * p.coeff 3) := by
    apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hab)).mp
    rw [← mul_assoc]
    linarith only [he,h.chord a b]
  have hu := pos_of_mul_pos_right (h.outer.1.trans_lt he') (mul_pos ha hb).le
  have hm := he'.trans_le (mul_le_mul (mul_le_mul hac hbd hb.le hc.le)
    (add_le_add_right (mul_le_mul_of_nonneg_right (add_le_add hac hbd) h.outer.2) _)
    hu.le (mul_pos hc (hc.trans hcd)).le)
  have hl := mul_lt_mul_of_pos_left hm (sub_pos.mpr hcd)
  linarith only [hl,h.chord c d]

theorem Sheet.transfer_sq (h : Sheet p 3) (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hcd : c < d) (hac : a ≤ c) (hbd : b ≤ d)
    (he : b ^ 2 * p.eval a < a ^ 2 * p.eval b) : d ^ 2 * p.eval c < c ^ 2 * p.eval d := by
  have hb := ha.trans hab
  have hd := hc.trans hcd
  have rate {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      (x * y) ^ 2 * p.coeff 3 - x * y * p.coeff 1 - (x + y) * p.coeff 0 =
        x * y * (x * y * p.coeff 3 - p.coeff 1 - (x⁻¹ + y⁻¹) * p.coeff 0) := by
    field_simp
    ring
  have hr := h.chord_sq a b
  rw [rate ha hb,← mul_assoc] at hr
  have hl := pos_of_mul_pos_right (hr ▸ sub_pos.mpr he :
    0 < (b - a) * (a * b) * (a * b * p.coeff 3 - p.coeff 1 - (a⁻¹ + b⁻¹) * p.coeff 0))
    (by have := sub_pos.mpr hab; positivity)
  have hm := hl.trans_le (sub_le_sub
    (sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul hac hbd hb.le hc.le) h.outer.2)
      (le_refl (p.coeff 1)))
    (mul_le_mul_of_nonneg_right (add_le_add (inv_anti₀ ha hac)
      (inv_anti₀ hb hbd)) h.outer.1))
  apply sub_pos.mp
  rw [h.chord_sq,rate hc hd]
  exact mul_pos (sub_pos.mpr hcd) (mul_pos (mul_pos hc hd) hm)

end SPR.N9.Ratio

