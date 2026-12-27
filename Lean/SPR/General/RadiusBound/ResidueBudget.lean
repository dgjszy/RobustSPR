import SPR.General.RadiusBound.ReflectionSlope
import SPR.General.RadiusBound.AffineFractions
import SPR.General.RadiusBound.WidthAxes
import SPR.General.RadiusBound.AxisWronskian

/-!
# Costs paid by the two genuine endpoints of an axis

The endpoint sign inequalities control the absolute residues of the
ordinary width polynomial. The reflected slope uses the analytic
estimate, while the reflected magnitude follows from a real difference
of partial fractions at the two opposite frequencies.
-/
namespace SPR.General.RadiusBound

open Polynomial
noncomputable section

/-- Euler logarithmic slope of a reflected axis. -/
def reflectedEuler (A : ℝ[X]) (x : ℝ) : ℝ :=
  -(x*A.derivative.eval (-x)/A.eval (-x))

/-- The numerator of the real quotient derivative. -/
def quotientNumerator (A B : ℝ[X]) (x : ℝ) : ℝ :=
  B.derivative.eval x*A.eval x-B.eval x*A.derivative.eval x

theorem eval_abs_neg_le {U : ℝ[X]} (hU : ∀ j, 0 ≤ U.coeff j) {x : ℝ} (hx : 0 ≤ x) :
    |U.eval (-x)| ≤ U.eval x := by
  have he := eval_abs_of_coeff_domination (p := U.comp (-X)) (q := U) hx (fun j ↦ by
    rw [WideBoxes.coeff_reflect_argument, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (hU j)])
  simpa using he

private theorem endpoint_residue_comparison {N : ℕ} {A B U : ℝ[X]} {a : Fin N → ℝ}
    {r e : ℝ} (hr : 0 ≤ r) (he : e = 1 ∨ e = -1)
    (hp : ∀ j, 0 ≤ e * residue A (B + C r * U) a j)
    (hm : ∀ j, 0 ≤ e * residue A (B - C r * U) a j) (j : Fin N) :
    r*|residue A U a j| ≤ |residue A B a j| ∧ 0 ≤ e*residue A B a j := by
  have hh₁ := hp j
  have hh₂ := hm j
  simp only [residue, eval_add, eval_sub, eval_mul, eval_C, add_div, sub_div, mul_div_assoc]
    at hh₁ hh₂
  have hab : |e*(r*residue A U a j)| ≤ e*residue A B a j := by
    apply abs_le.mpr
    unfold residue
    constructor <;> linarith only [hh₁,hh₂]
  have he' : |e|=1 := by rcases he with rfl | rfl <;> norm_num
  rw [abs_mul,he', one_mul, abs_mul, abs_of_nonneg hr] at hab
  have he'' : e*residue A B a j ≤ |residue A B a j| :=
    (le_abs_self _).trans (by rw [abs_mul,he',one_mul])
  exact ⟨hab.trans he'',(mul_nonneg hr (abs_nonneg _)).trans hab⟩

private theorem endpoint_residue_sum_le {N : ℕ} {A B U : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = C A.leadingCoeff * nodeProduct a) (hAn : A ≠ 0) (ha : Function.Injective a)
    (hB : B.natDegree ≤ N + 1) {x : ℝ} (hx : ∀ j, x ≠ a j)
    {r e : ℝ} (hr : 0 ≤ r) (he : e = 1 ∨ e = -1)
    (hd : e * (B.coeff (N + 1)/A.leadingCoeff) ≤ 0)
    (hp : ∀ j, 0 ≤ e * residue A (B + C r * U) a j)
    (hm : ∀ j, 0 ≤ e * residue A (B - C r * U) a j) :
    r*(∑ j, |residue A U a j|/(x-a j)^2) ≤
      |quotientNumerator A B x|/(A.eval x)^2 := by
  obtain ⟨d₀,d₁,hd₁,_,hfrac⟩ := real_affine_fractions hA hAn ha hB
  have hs : e*d₁ ≤ 0 := by
    have hh : B.coeff (N+1)/A.leadingCoeff = d₁ := by
      rw [← hd₁]
      exact mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr hAn)
    simpa only [hh] using hd
  have hsign (j : Fin N) := (endpoint_residue_comparison hr he hp hm j).2
  have happ (j : Fin N) : |residue A B a j| = e*residue A B a j := by
    rcases he with rfl | rfl
    · have h := hsign j
      simpa only [one_mul] using abs_of_nonneg (by simpa using h)
    · have h := hsign j
      simpa only [neg_one_mul] using abs_of_nonpos (by simpa using h)
  have h := quotient_euler_of_fractions hA hAn hfrac hx
  change quotientNumerator A B x/(A.eval x)^2 = _ at h
  have hf : (∑ j, |residue A B a j|/(x-a j)^2) =
      e*(∑ j, residue A B a j/(x-a j)^2) := by
    simp only [happ, Finset.mul_sum, mul_div_assoc]
  apply le_trans _ (show (∑ j, |residue A B a j|/(x-a j)^2) ≤ _ from ?_)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (endpoint_residue_comparison hr he hp hm j).1 (sq_nonneg _)
  · rw [← abs_of_nonneg (sq_nonneg (A.eval x)), ← abs_div, h, hf]
    have ht : e*(∑ j, residue A B a j/(x-a j)^2) ≤
        -e*(d₁-∑ j, residue A B a j/(x-a j)^2) := by
      linarith only [hs]
    refine ht.trans ((le_abs_self _).trans_eq ?_)
    rw [abs_mul]
    rcases he with rfl | rfl <;> norm_num

private theorem reflected_fraction_difference {N : ℕ} {A U : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = C A.leadingCoeff * nodeProduct a) (hAn : A ≠ 0) (ha : Function.Injective a)
    (ha₀ : ∀ j, 0 ≤ a j) (hU : U.natDegree ≤ N) {x : ℝ} (hx : 0 < x)
    (hax : ∀ j, x ≠ a j) :
    |U.eval x/A.eval x-U.eval (-x)/A.eval (-x)| ≤
      2*x*(∑ j, |residue A U a j|/(x-a j)^2) := by
  have hneg (j : Fin N) : -x ≠ a j := ne_of_lt (by linarith only [hx,ha₀ j])
  obtain ⟨d₀,d₁,_,hD,hfrac⟩ := real_affine_fractions hA hAn ha (hU.trans (by omega))
  rw [hfrac x hax, hfrac (-x) hneg, (hD hU).2, zero_mul, zero_mul, add_zero, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  have he : residue A U a j/(x-a j)-residue A U a j/(-x-a j) =
      (-2*x)*residue A U a j/((x-a j)*(-x-a j)) := by
    field_simp [sub_ne_zero.mpr (hax j),sub_ne_zero.mpr (hneg j)]
    ring
  rw [he, abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg hx.le]
  norm_num
  have hh : |x-a j| ≤ |-x-a j| := by
    rw [abs_of_nonpos (show -x-a j ≤ 0 by linarith only [hx,ha₀ j])]
    exact abs_le.mpr ⟨by linarith only [hx],by linarith only [ha₀ j]⟩
  have hpos : 0 < |x-a j|^2 := sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hax j)))
  have hle : (x-a j)^2 ≤ |x-a j| * |-x-a j| := by
    rw [← sq_abs (x-a j), pow_two]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_left (by positivity) (by rwa [sq_abs] at hpos) hle

/-- The two endpoint signs imply both width budgets away from the roots of the fixed axis. -/
theorem endpoint_width_budgets {C : ℝ}
    (hC : ∀ {N : ℕ} {A U : ℝ[X]} {a : Fin N → ℝ},
      A = Polynomial.C A.leadingCoeff * nodeProduct a → Function.Injective a →
      (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ U.coeff j) → U.natDegree ≤ N →
      ∀ {x : ℝ}, 0 < x → A.eval x ≠ 0 →
        U.eval x / |A.eval x| * |reflectedSlope A x| ≤
          C * x*∑ j, U.eval (a j) / (|A.derivative.eval (a j)| * (x - a j)^2))
    (hC₀ : 0 ≤ C) {N : ℕ} {A B U : ℝ[X]} {a : Fin N → ℝ}
    (hA : A = Polynomial.C A.leadingCoeff * nodeProduct a) (hAn : A ≠ 0)
    (ha : Function.Injective a) (ha₀ : ∀ j, 0 ≤ a j)
    (hB : B.natDegree ≤ N + 1) (hU : U.natDegree ≤ N) (hU₀ : ∀ j, 0 ≤ U.coeff j)
    {x : ℝ} (hx : 0 < x) (hax : ∀ j, x ≠ a j)
    {r e : ℝ} (hr : 0 ≤ r) (he : e = 1 ∨ e = -1)
    (hd : e * (B.coeff (N + 1)/A.leadingCoeff) ≤ 0)
    (hp : ∀ j, 0 ≤ e * residue A (B + Polynomial.C r * U) a j)
    (hm : ∀ j, 0 ≤ e * residue A (B - Polynomial.C r * U) a j) :
    r*U.eval x*|(euler A).eval x-reflectedEuler A x*A.eval x| ≤
      C*x*|quotientNumerator A B x| ∧
    r*U.eval x*|A.eval x| * (1-|A.eval x|/|A.eval (-x)|) ≤
      2*x*|quotientNumerator A B x| := by
  have hAx := eval_ne_of_node_factor hA hAn hax
  have hn := eval_ne_of_node_factor hA hAn
    (x := -x) (fun j ↦ ne_of_lt (by linarith only [hx,ha₀ j]))
  have hsq := sq_pos_of_ne_zero hAx
  have hsum := endpoint_residue_sum_le hA hAn ha hB hax hr he hd hp hm
  have hUpos (y : ℝ) (hy : 0 ≤ y) : 0 ≤ U.eval y :=
    (abs_nonneg _).trans (eval_abs_neg_le hU₀ hy)
  constructor
  · have hh := hC hA ha ha₀ hU₀ hU hx hAx
    have heq : |(euler A).eval x-reflectedEuler A x*A.eval x| =
        |A.eval x| * |reflectedSlope A x| := by
      rw [← abs_mul]
      congr 1
      unfold reflectedSlope reflectedEuler
      rw [eval_euler]
      field_simp [hAx,hn]
      ring
    have h' : U.eval x/|A.eval x| * |reflectedSlope A x| ≤
        C*x*(∑ j, |residue A U a j|/(x-a j)^2) := by
      convert hh using 1
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [residue, abs_div, abs_of_nonneg (hUpos _ (ha₀ j)), div_div]
    have hcost := mul_le_mul_of_nonneg_left h' hr
    have hsv := mul_le_mul_of_nonneg_left hsum (mul_nonneg hC₀ hx.le)
    have hR : r*(U.eval x/|A.eval x| * |reflectedSlope A x|) ≤
        C*x*(|quotientNumerator A B x|/(A.eval x)^2) := by
      linarith only [hcost,hsv]
    have hfinal := mul_le_mul_of_nonneg_right hR hsq.le
    rw [heq]
    convert hfinal using 1
    · rw [← sq_abs (A.eval x)]
      field_simp [abs_ne_zero.mpr hAx]
    · rw [mul_assoc (C*x), div_mul_cancel₀ _ hsq.ne']
  · have hdiff := reflected_fraction_difference hA hAn ha ha₀ hU hx hax
    have hb : U.eval x/|A.eval x| * (1-|A.eval x|/|A.eval (-x)|) ≤
        |U.eval x/A.eval x-U.eval (-x)/A.eval (-x)| := by
      have ht := abs_sub_abs_le_abs_sub (U.eval x/A.eval x) (U.eval (-x)/A.eval (-x))
      rw [abs_div, abs_div, abs_of_nonneg (hUpos _ hx.le)] at ht
      have hO := div_le_div_of_nonneg_right (eval_abs_neg_le hU₀ hx.le) (abs_nonneg (A.eval (-x)))
      have hh : U.eval x/|A.eval x| * (1-|A.eval x|/|A.eval (-x)|) =
          U.eval x/|A.eval x|-U.eval x/|A.eval (-x)| := by
        field_simp [abs_ne_zero.mpr hAx, abs_ne_zero.mpr hn]
      rw [hh]
      linarith only [ht,hO]
    have hcost := mul_le_mul_of_nonneg_left (hb.trans hdiff) hr
    have hB := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*x by positivity)
    have hR : r*(U.eval x/|A.eval x| * (1-|A.eval x|/|A.eval (-x)|)) ≤
        2*x*(|quotientNumerator A B x|/(A.eval x)^2) := by
      linarith only [hcost,hB]
    have hfinal := mul_le_mul_of_nonneg_right hR hsq.le
    convert hfinal using 1
    · rw [← sq_abs (A.eval x)]
      field_simp [abs_ne_zero.mpr hAx, abs_ne_zero.mpr hn]
    · rw [mul_assoc (2*x), div_mul_cancel₀ _ hsq.ne']

end
end SPR.General.RadiusBound
