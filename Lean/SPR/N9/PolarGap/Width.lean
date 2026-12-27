import SPR.N9.PolarGap.Price
import SPR.N9.PolarGap.Obstruction

/-!
# A polynomial with nonnegative coefficients preserves the obstruction

There is no degree bound on the ordinary width in this argument.
-/
namespace SPR.N9.PolarGap
noncomputable section
open Polynomial Set Jet

variable {W : ℝ[X]} {a m j p q t : ℝ}

def poly (W : ℝ[X]) : Jet where
  v t := W.eval t
  d t := W.derivative.eval t
  e t := W.derivative.derivative.eval t
  k t := W.derivative.derivative.derivative.eval t

theorem poly_at (W : ℝ[X]) (t : ℝ) : (poly W).At t :=
  ⟨W.hasDerivAt t, W.derivative.hasDerivAt t, W.derivative.derivative.hasDerivAt t⟩

theorem nonnegStep (h : ∀ i, 0 ≤ W.coeff i) (i : ℕ) : 0 ≤ W.derivative.coeff i := by
  rw [coeff_derivative]
  exact mul_nonneg (h _) (by positivity)

theorem amount (h : ∀ i, 0 ≤ W.coeff i) (ht : 0 < t) : 0 ≤ W.eval t := by
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h i) (pow_pos ht _).le

def bill (W : ℝ[X]) (j p q : ℝ) := (poly W).times (cost j p q)

theorem bends (ha : 0 < a) (hm : m < j) (hj : j < p) (hp : p < q)
    (hw : ∀ i, 0 ≤ W.coeff i) (hw' : ∀ t, 0 < t → 0 < W.eval t)
    (h : (p - j) * (q - j) ≤ (j - m) ^ 2) : Bending a m (bill W j p q).v (bill W j p q).d := by
  have hd (z : ℝ) (hz : z ∈ Icc a m) : (bill W j p q).At z := by
    have h₁ := hz.2.trans_lt (hm.trans hj)
    exact (poly_at W z).times (cost_at h₁ (h₁.trans hp))
  refine bend (h := (bill W j p q).e) (k := (bill W j p q).k) (fun z hz => (hd z hz).first)
    (fun z hz => (hd z hz).second) (fun z hz => (hd z hz).third) ?_
  intro z hz
  have u := ha.trans hz.1
  exact strong (F := poly W) (hw' z u) (amount (nonnegStep hw) u)
    (amount (nonnegStep (nonnegStep hw)) u)
    (amount (nonnegStep (nonnegStep (nonnegStep hw))) u) (short hz.2.le hm hj hp h)

end
end SPR.N9.PolarGap
