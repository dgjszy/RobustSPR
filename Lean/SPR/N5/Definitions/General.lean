import SPR.N5.Definitions.Frequency

/-! Six unrestricted real numerator coefficients, including weak quartic numerators.
## 与论文的对应

论文 §1–2：基本对象、精确主命题与虚轴分解。
将六个系数还原为分子，并把全实频率的严格正实性转为半轴上的配对严格正性。
-/
namespace SPR.N5.Direct

noncomputable section
open Polynomial Complex

/-- 分子从五次项到常数项的六个系数；不预先假设首项非零。 -/
abbrev Vec6 := Fin 6 → ℝ

/-- 由六个实系数重建分子，实际次数可能低于五。 -/
def numeratorPoly (b : Vec6) : ℝ[X] :=
  C (b 0) * X ^ 5 + C (b 1) * X ^ 4 + C (b 2) * X ^ 3 +
    C (b 3) * X ^ 2 + C (b 4) * X + C (b 5)

/-- 论文中的 E_b(t)=b₁t²−b₃t+b₅。 -/
def numeratorEven (b : Vec6) (t : ℝ) : ℝ := b 1 * t ^ 2 - b 3 * t + b 5

/-- 论文中的 O_b(t)=b₀t²−b₂t+b₄。 -/
def numeratorOdd (b : Vec6) (t : ℝ) : ℝ := b 0 * t ^ 2 - b 2 * t + b 4

/-- 论文中的 P_{a,b}(t)=E_b(t)E_a(t)+t O_b(t)O_a(t)。 -/
def generalPairing (a : Poly5) (b : Vec6) (t : ℝ) : ℝ :=
  numeratorEven b t * evenPart a t + t * (numeratorOdd b t * oddPart a t)

theorem numeratorPoly_degree (b : Vec6) (hb : b 0 ≠ 0) :
    (numeratorPoly b).natDegree = 5 := by
  unfold numeratorPoly
  compute_degree!

theorem numerator_frequency_eq (b : Vec6) (ω : ℝ) :
    eval (I * (ω : ℂ)) ((numeratorPoly b).map (algebraMap ℝ ℂ)) =
      (numeratorEven b (ω ^ 2) : ℂ) + I * (ω : ℂ) * (numeratorOdd b (ω ^ 2) : ℂ) := by
  simp only [numeratorPoly, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    numeratorEven, numeratorOdd, ofReal_add, ofReal_sub, ofReal_mul, ofReal_pow]
  apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

theorem general_real_ratio_eq (a : Poly5) (b : Vec6) (ω : ℝ) :
    (eval (I * (ω : ℂ)) ((numeratorPoly b).map (algebraMap ℝ ℂ)) /
      frequencyValue a ω).re = generalPairing a b (ω ^ 2) /
        Complex.normSq (frequencyValue a ω) := by
  rw [Complex.div_re, frequencyValue_re, frequencyValue_im, numerator_frequency_eq]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_im, I_im, ofReal_im,
    zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_im, add_zero]
  unfold generalPairing
  rw [← add_div]
  congr 1
  ring

theorem general_frequencySPR_iff {a : Poly5} (ha : IsHurwitz a.toPoly) (b : Vec6) :
    FrequencySPR a.toPoly (numeratorPoly b) ↔
      ∀ t : ℝ, 0 ≤ t → 0 < generalPairing a b t := by
  have hω (ω : ℝ) :
      0 < (eval (I * (ω : ℂ)) ((numeratorPoly b).map (algebraMap ℝ ℂ)) /
        frequencyValue a ω).re ↔ 0 < generalPairing a b (ω ^ 2) := by
    rw [general_real_ratio_eq]
    exact div_pos_iff_of_pos_right
      (Complex.normSq_pos.mpr (hurwitz_frequencyValue_ne_zero ha ω))
  constructor
  · intro h t ht
    simpa only [Real.sq_sqrt ht] using (hω (Real.sqrt t)).mp (h (Real.sqrt t))
  · intro h ω
    exact (hω ω).mpr (h (ω ^ 2) (sq_nonneg ω))

end
end SPR.N5.Direct
