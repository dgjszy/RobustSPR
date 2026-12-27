import SPR.N8.Price44.Bounds

/-!
# Correlated numerator and denominator estimates without division by cell endpoints
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

variable {a b q : Fr} {x y z : ℝ}

theorem rise (hx : Hi a x) (hy : Lo b y) (hz : Lo q z)
    (hp : 0 < y + z * x) : Hi (a / (b + q * a)) (x / (y + z * x)) := by
  refine ⟨div_nonneg hx.nn hp.le,?_⟩
  have ha := hx.le
  have hb := hy.le
  have hh := hz.le
  change x/(y+z*x)*((↑(a.d*(b.n*(q.d*a.d)+q.n*a.n*b.d))):ℝ) ≤
    (↑(a.n*(b.d*(q.d*a.d))):ℝ)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul ha hb (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ q.d*a.d),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ x*a.d*a.n*b.d by have := hx.nn; positivity)]

theorem fall (hx : Lo a x) (hy : Hi b y) (hz : Hi q z)
    (hp : 0 < y + z * x) : Lo (a / (b + q * a)) (x / (y + z * x)) := by
  refine ⟨div_nonneg hx.nn hp.le,?_⟩
  have ha := hx.le
  have hb := hy.le
  have hh := hz.le
  change (↑(a.n*(b.d*(q.d*a.d))):ℝ) ≤
    x/(y+z*x)*((↑(a.d*(b.n*(q.d*a.d)+q.n*a.n*b.d))):ℝ)
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  push_cast
  have := hx.nn
  have := hy.nn
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul ha hb (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ q.d*a.d),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ x*a.d*a.n*b.d by positivity)]

theorem cap (hx : Hi a x) : Hi (a / (1 + a)) (x / (1 + x)) := by
  have hx' := hx.nn
  refine ⟨div_nonneg hx' (by positivity),?_⟩
  change x/(1+x)*(↑(a.d*(1*a.d+a.n*1)):ℝ) ≤ (↑(a.n*(1*a.d)):ℝ)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hx.le (Nat.cast_nonneg (α:=ℝ) a.d)]

end Test

end
end SPR.N8.Price44
