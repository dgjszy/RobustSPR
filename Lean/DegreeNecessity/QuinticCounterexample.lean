import Mathlib

/-!
# 五阶严格 Hurwitz 区间族：公共四次分子不一定存在

本文件证明一般存在性命题 `MainStatement` 为假。具体五个区间见 `Counterexample.K`。
`Counterexample.robustlyHurwitz` 证明全族严格 Hurwitz；
`Counterexample.no_common_degree_le_four` 排除所有次数至多四的公共分子。
总结果：`exists_robustlyHurwitz_no_common_quartic`、`not_mainStatement`。
`counterexample_with_finite_witness` 同时给出五个区间的严格正宽度、全族稳定性，
以及每个次数至多四的实分子对应的有限实频率反例（分母在该频率非零）。

具体区间依次为
`[1, 200/9]`、`[104001/100, 108101/100]`、
`[2734/3, 1000001/1000]`、`[5454/5, 200002/5]`、`[1, 8002/9]`。
这些区间的五个系数独立变化；反例不依靠区间退化。

证明分为两部分：
1. 在三个公共分隔点 `201/200, 8001/200, 200001/200` 检查奇偶部符号，
   用中间值定理和正实分解排除整个闭右半平面的根。
2. 写 `b(s) = v₀ + v₁ s + v₂ s² + v₃ s³ + v₄ s⁴`、`t = ω²`，则
   `Re(b(iω)/a(iω)) = lowerCross a v t / ‖a(iω)‖²`。
   六个固定分母/平方频率对的 `lowerCross` 存在严格正权重，使加权和恒为零，
   因而其中至少一个实部不大于零。

不存在性只使用六个有限平方频率和六个严格正的整数权重。其加权实部配对恒等于零，
而假设任何公共分子存在，会使该和严格为正。具体数值和恒等式均由 Lean 核验。
本文件只导入 Mathlib，不依赖数值求解器、外部 SPR 定理或此前的研究性约化。
-/

namespace SPR.IntervalQuinticN5_3

noncomputable section
open Polynomial Set

def value (p : ℝ[X]) (z : ℂ) : ℂ := Polynomial.aeval z p


structure Quintic where
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ
  a4 : ℝ
  a5 : ℝ
  deriving DecidableEq

/-- `s^5 + a₁ s^4 + a₂ s^3 + a₃ s² + a₄ s + a₅`。 -/
def Quintic.toPoly (a : Quintic) : ℝ[X] :=
  X ^ 5 + C a.a1 * X ^ 4 + C a.a2 * X ^ 3 +
    C a.a3 * X ^ 2 + C a.a4 * X + C a.a5

theorem Quintic.monic (a : Quintic) : a.toPoly.Monic := by
  unfold Quintic.toPoly
  monicity!

theorem Quintic.natDegree (a : Quintic) : a.toPoly.natDegree = 5 := by
  unfold Quintic.toPoly
  compute_degree!

@[simp] theorem Quintic.coeff_zero (a : Quintic) : a.toPoly.coeff 0 = a.a5 := by
  norm_num [Quintic.toPoly, Polynomial.coeff_X]

@[simp] theorem Quintic.coeff_one (a : Quintic) : a.toPoly.coeff 1 = a.a4 := by
  norm_num [Quintic.toPoly, Polynomial.coeff_X]

@[simp] theorem Quintic.coeff_two (a : Quintic) : a.toPoly.coeff 2 = a.a3 := by
  norm_num [Quintic.toPoly, Polynomial.coeff_X]

@[simp] theorem Quintic.coeff_three (a : Quintic) : a.toPoly.coeff 3 = a.a2 := by
  norm_num [Quintic.toPoly, Polynomial.coeff_X]

@[simp] theorem Quintic.coeff_four (a : Quintic) : a.toPoly.coeff 4 = a.a1 := by
  norm_num [Quintic.toPoly, Polynomial.coeff_X]

@[simp] theorem Quintic.coeff_five (a : Quintic) : a.toPoly.coeff 5 = 1 := by
  simpa only [a.natDegree] using a.monic.coeff_natDegree

/-- 五个有限实闭区间；不要求任何区间具有正宽度。 -/
structure Box where
  lower : Quintic
  upper : Quintic
  h1 : lower.a1 ≤ upper.a1
  h2 : lower.a2 ≤ upper.a2
  h3 : lower.a3 ≤ upper.a3
  h4 : lower.a4 ≤ upper.a4
  h5 : lower.a5 ≤ upper.a5

def Box.Contains (K : Box) (a : Quintic) : Prop :=
  K.lower.a1 ≤ a.a1 ∧ a.a1 ≤ K.upper.a1 ∧
  K.lower.a2 ≤ a.a2 ∧ a.a2 ≤ K.upper.a2 ∧
  K.lower.a3 ≤ a.a3 ∧ a.a3 ≤ K.upper.a3 ∧
  K.lower.a4 ≤ a.a4 ∧ a.a4 ≤ K.upper.a4 ∧
  K.lower.a5 ≤ a.a5 ∧ a.a5 ≤ K.upper.a5

theorem Box.lower_mem (K : Box) : K.Contains K.lower := by
  exact ⟨le_rfl, K.h1, le_rfl, K.h2, le_rfl, K.h3,
    le_rfl, K.h4, le_rfl, K.h5⟩


/-- 所有复根的实部都严格小于零。 -/
def StrictHurwitz (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, value p z = 0 → z.re < 0

def Box.RobustlyHurwitz (K : Box) : Prop :=
  ∀ a : Quintic, K.Contains a → StrictHurwitz a.toPoly

def FrequencyWSPR (b a : ℝ[X]) : Prop :=
  ∀ ω : ℝ, 0 < (value b (Complex.I*(ω : ℂ))/value a (Complex.I*(ω : ℂ))).re

def Box.HasCommonWSPR (K : Box) : Prop :=
  ∃ b : ℝ[X], b.natDegree = 4 ∧
    ∀ a : Quintic, K.Contains a → FrequencyWSPR b a.toPoly

/-- 用户提出的一般存在性命题；文末证明其否定。 -/
def MainStatement : Prop := ∀ K : Box, K.RobustlyHurwitz → K.HasCommonWSPR

def evenDen (a : Quintic) (t : ℝ) : ℝ := a.a1*t^2-a.a3*t+a.a5
def oddDen (a : Quintic) (t : ℝ) : ℝ := t^2-a.a2*t+a.a4


inductive Corner where
  | ll | ul | uu | lu
  deriving DecidableEq, Fintype


def Box.corner (K : Box) : Corner → Quintic
  | .ll => ⟨K.lower.a1, K.upper.a2, K.upper.a3, K.lower.a4, K.lower.a5⟩
  | .ul => ⟨K.upper.a1, K.upper.a2, K.lower.a3, K.lower.a4, K.upper.a5⟩
  | .uu => ⟨K.upper.a1, K.lower.a2, K.lower.a3, K.upper.a4, K.upper.a5⟩
  | .lu => ⟨K.lower.a1, K.lower.a2, K.upper.a3, K.upper.a4, K.lower.a5⟩

theorem Box.corner_mem (K : Box) (c : Corner) : K.Contains (K.corner c) := by
  cases c <;> simp [Box.Contains, Box.corner, K.h1, K.h2, K.h3, K.h4, K.h5]

theorem Box.component_bounds {K : Box} {a : Quintic} (ha : K.Contains a)
    {t : ℝ} (ht : 0 ≤ t) :
    evenDen (K.corner .ll) t ≤ evenDen a t ∧
    evenDen a t ≤ evenDen (K.corner .uu) t ∧
    oddDen (K.corner .ll) t ≤ oddDen a t ∧
    oddDen a t ≤ oddDen (K.corner .uu) t := by
  rcases ha with ⟨h1l, h1u, h2l, h2u, h3l, h3u, h4l, h4u, h5l, h5u⟩
  simp only [evenDen, oddDen, Box.corner]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h1l) (sq_nonneg t),
      mul_nonneg (sub_nonneg.mpr h3u) ht, h5l]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h1u) (sq_nonneg t),
      mul_nonneg (sub_nonneg.mpr h3l) ht, h5u]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h2u) ht, h4l]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h2l) ht, h4u]


def Box.evenLower (K : Box) (t : ℝ) : ℝ := evenDen (K.corner .ll) t
def Box.evenUpper (K : Box) (t : ℝ) : ℝ := evenDen (K.corner .uu) t
def Box.oddLower (K : Box) (t : ℝ) : ℝ := oddDen (K.corner .ll) t
def Box.oddUpper (K : Box) (t : ℝ) : ℝ := oddDen (K.corner .uu) t


theorem denominator_axis (a : Quintic) (ω : ℝ) :
    value a.toPoly (Complex.I * (ω : ℂ)) =
      (evenDen a (ω ^ 2) : ℂ) + Complex.I * (ω : ℂ) * (oddDen a (ω ^ 2) : ℂ) := by
  simp only [value, Quintic.toPoly, map_add, map_mul, map_pow,
    Polynomial.aeval_X, Polynomial.aeval_C, evenDen, oddDen,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;> ring


abbrev LowerVector := Fin 5 → ℝ

def lowerPolynomial (v : LowerVector) : ℝ[X] :=
  C (v 0) + C (v 1) * X + C (v 2) * X ^ 2 + C (v 3) * X ^ 3 + C (v 4) * X ^ 4

theorem lowerPolynomial_degree (v : LowerVector) : (lowerPolynomial v).natDegree ≤ 4 := by
  unfold lowerPolynomial
  compute_degree!

def lowerEven (v : LowerVector) (t : ℝ) : ℝ := v 4 * t ^ 2 - v 2 * t + v 0
def lowerOdd (v : LowerVector) (t : ℝ) : ℝ := v 1 - v 3 * t

def lowerCross (a : Quintic) (v : LowerVector) (t : ℝ) : ℝ :=
  lowerEven v t * evenDen a t + t * lowerOdd v t * oddDen a t


theorem lowerPolynomial_axis (v : LowerVector) (ω : ℝ) :
    value (lowerPolynomial v) (Complex.I * (ω : ℂ)) =
      (lowerEven v (ω ^ 2) : ℂ) + Complex.I * (ω : ℂ) * (lowerOdd v (ω ^ 2) : ℂ) := by
  simp only [value, lowerPolynomial, map_add, map_mul, map_pow,
    Polynomial.aeval_X, Polynomial.aeval_C, lowerEven, lowerOdd,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

theorem lower_real_ratio (a : Quintic) (v : LowerVector) (ω : ℝ) :
    (value (lowerPolynomial v) (Complex.I * (ω : ℂ)) /
      value a.toPoly (Complex.I * (ω : ℂ))).re =
        lowerCross a v (ω ^ 2) / Complex.normSq (value a.toPoly (Complex.I * (ω : ℂ))) := by
  rw [Complex.div_re, denominator_axis, lowerPolynomial_axis]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, one_mul, sub_zero, zero_add, add_zero]
  rw [← add_div]
  congr 1
  unfold lowerCross
  ring

theorem lower_frequency_iff_cross {a : Quintic} (ha : StrictHurwitz a.toPoly)
    (v : LowerVector) : FrequencyWSPR (lowerPolynomial v) a.toPoly ↔
      ∀ t : ℝ, 0 ≤ t → 0 < lowerCross a v t := by
  have hω (ω : ℝ) :
      0 < (value (lowerPolynomial v) (Complex.I * (ω : ℂ)) /
        value a.toPoly (Complex.I * (ω : ℂ))).re ↔ 0 < lowerCross a v (ω ^ 2) := by
    rw [lower_real_ratio]
    apply div_pos_iff_of_pos_right
    apply Complex.normSq_pos.mpr
    intro hz
    have h := ha (Complex.I * (ω : ℂ)) hz
    simp at h
  constructor
  · intro h t ht
    simpa only [Real.sq_sqrt ht] using (hω (Real.sqrt t)).mp (h (Real.sqrt t))
  · intro h ω
    exact (hω ω).mpr (h (ω^2) (sq_nonneg ω))


theorem lowerPolynomial_coefficient (v : LowerVector) (i : Fin 5) :
    (lowerPolynomial v).coeff i.val = v i := by
  fin_cases i <;> simp [lowerPolynomial]


theorem lowerPolynomial_of_coefficients {p : ℝ[X]} (hd : p.natDegree ≤ 4) :
    lowerPolynomial (fun i : Fin 5 => p.coeff i.val) = p := by
  apply Polynomial.ext
  intro k
  by_cases hk : k < 5
  · exact lowerPolynomial_coefficient (fun i : Fin 5 => p.coeff i.val) ⟨k,hk⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (lowerPolynomial_degree _) (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (by omega))]


theorem root_between_strict_signs {f : ℝ → ℝ} (hf : Continuous f) {x y : ℝ}
    (hxy : x < y) (hx : f x < 0) (hy : 0 < f y) :
    ∃ r : ℝ, x < r ∧ r < y ∧ f r = 0 := by
  obtain ⟨r,hr,hfr⟩ := intermediate_value_Icc hxy.le hf.continuousOn ⟨hx.le,hy.le⟩
  refine ⟨r,lt_of_le_of_ne hr.1 ?_,lt_of_le_of_ne hr.2 ?_,hfr⟩
  · intro he
    rw [← he] at hfr
    linarith
  · intro he
    rw [he] at hfr
    linarith

theorem root_between_reverse_signs {f : ℝ → ℝ} (hf : Continuous f) {x y : ℝ}
    (hxy : x < y) (hx : 0 < f x) (hy : f y < 0) :
    ∃ r : ℝ, x < r ∧ r < y ∧ f r = 0 := by
  obtain ⟨r,hrx,hry,hr⟩ := root_between_strict_signs hf.neg hxy
    (neg_neg_of_pos hx) (neg_pos.mpr hy)
  exact ⟨r,hrx,hry,neg_eq_zero.mp hr⟩


theorem complex_quadratic_no_right_zero {z : ℂ} {r : ℝ}
    (hz : 0 < z.re) (hr : 0 < r) : z^2+(r : ℂ) ≠ 0 := by
  intro heq
  have hi := congrArg Complex.im heq
  have he := congrArg Complex.re heq
  simp only [pow_two,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
    Complex.zero_im,add_zero] at hi
  have hxy : z.re*z.im = 0 := by nlinarith only [hi]
  have hy : z.im = 0 := (mul_eq_zero.mp hxy).resolve_left (ne_of_gt hz)
  simp only [pow_two,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.zero_re,hy,mul_zero,sub_zero] at he
  nlinarith only [he,sq_nonneg z.re,hr]

theorem complex_quadratic_admittance_pos {z : ℂ} {r : ℝ}
    (hz : 0 < z.re) (hr : 0 < r) : 0 < (z/(z^2+(r : ℂ))).re := by
  have hden := complex_quadratic_no_right_zero hz hr
  rw [Complex.div_re,← add_div]
  apply div_pos ?_ (Complex.normSq_pos.mpr hden)
  have hp := mul_pos hz (add_pos_of_nonneg_of_pos
    (add_nonneg (sq_nonneg z.re) (sq_nonneg z.im)) hr)
  convert hp using 1
  simp [pow_two,Complex.mul_re,Complex.mul_im]
  ring

/-- 五次 Hermite--Biehler 的充分方向：两个奇部根处的偶部符号给出严格 Hurwitz。
证明使用三个正系数的无损正实分解，不预设原多项式稳定。 -/
theorem Quintic.strictHurwitz_of_odd_roots (a : Quintic) {r s : ℝ}
    (hr : 0 < r) (hrs : r < s) (ha5 : 0 < a.a5)
    (hodd : ∀ t : ℝ, oddDen a t = (t-r)*(t-s))
    (hEr : evenDen a r < 0) (hEs : 0 < evenDen a s) : StrictHurwitz a.toPoly := by
  classical
  have hs : 0 < s := hr.trans hrs
  let A : ℝ := a.a5/(r*s)
  let B : ℝ := -(evenDen a r)/(r*(s-r))
  let D : ℝ := evenDen a s/(s*(s-r))
  have hA : 0 < A := div_pos ha5 (mul_pos hr hs)
  have hB : 0 < B := div_pos (neg_pos.mpr hEr) (mul_pos hr (sub_pos.mpr hrs))
  have hD : 0 < D := div_pos hEs (mul_pos hs (sub_pos.mpr hrs))
  have ho0 := hodd 0
  have ho1 := hodd 1
  simp only [oddDen] at ho0 ho1
  have ha4 : a.a4 = r*s := by nlinarith only [ho0]
  have ha2 : a.a2 = r+s := by nlinarith only [ho0,ho1]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
  have hsrC : (s : ℂ)-(r : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hrs))
  have hsr : s-r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hrs)
  have hsum : a.a1 = A+B+D := by
    dsimp [A,B,D,evenDen]
    field_simp [ne_of_gt hr,ne_of_gt hs,hsr]
    ring
  have hmiddle : a.a3 = A*(r+s)+B*s+D*r := by
    dsimp [A,B,D,evenDen]
    field_simp [ne_of_gt hr,ne_of_gt hs,hsr]
    ring
  have hconstant : a.a5 = A*r*s := by
    dsimp [A]
    field_simp
  have hEven (z : ℂ) :
      (a.a1 : ℂ)*z^4+(a.a3 : ℂ)*z^2+(a.a5 : ℂ) =
        (A : ℂ)*(z^2+(r : ℂ))*(z^2+(s : ℂ))+
        (B : ℂ)*z^2*(z^2+(s : ℂ))+(D : ℂ)*z^2*(z^2+(r : ℂ)) := by
    rw [hsum,hmiddle,hconstant]
    push_cast
    ring
  have hfactor (z : ℂ) :
      value a.toPoly z = z*(z^2+(r : ℂ))*(z^2+(s : ℂ))+
        ((a.a1 : ℂ)*z^4+(a.a3 : ℂ)*z^2+(a.a5 : ℂ)) := by
    simp [Quintic.toPoly,value,ha2,ha4]
    ring
  have hright (z : ℂ) (hz : 0 < z.re) : value a.toPoly z ≠ 0 := by
    have hz0 : z ≠ 0 := by intro heq; simp [heq] at hz
    have hzr := complex_quadratic_no_right_zero hz hr
    have hzs := complex_quadratic_no_right_zero hz hs
    have hiden : value a.toPoly z/(z*(z^2+(r : ℂ))*(z^2+(s : ℂ))) =
        1+(A : ℂ)/z+(B : ℂ)*(z/(z^2+(r : ℂ)))+(D : ℂ)*(z/(z^2+(s : ℂ))) := by
      rw [hfactor,hEven]
      field_simp [hz0,hzr,hzs]
      ring
    have hinv : 0 < (z⁻¹).re := by
      rw [Complex.inv_re]
      exact div_pos hz (Complex.normSq_pos.mpr hz0)
    have hp0 : 0 < ((A : ℂ)/z).re := by
      simpa [div_eq_mul_inv,Complex.mul_re] using mul_pos hA hinv
    have hp1 : 0 < ((B : ℂ)*(z/(z^2+(r : ℂ)))).re := by
      simpa [Complex.mul_re] using mul_pos hB (complex_quadratic_admittance_pos hz hr)
    have hp2 : 0 < ((D : ℂ)*(z/(z^2+(s : ℂ)))).re := by
      simpa [Complex.mul_re] using mul_pos hD (complex_quadratic_admittance_pos hz hs)
    intro hzero
    have heq := congrArg Complex.re hiden
    rw [hzero,zero_div] at heq
    simp only [Complex.zero_re,Complex.add_re,Complex.one_re] at heq
    linarith only [hp0,hp1,hp2,heq]
  have haxis (w : ℝ) : value a.toPoly (Complex.I*(w : ℂ)) ≠ 0 := by
    intro hzero
    have hre : evenDen a (w^2) = 0 := by
      have h := congrArg Complex.re hzero
      rw [denominator_axis] at h
      simpa using h
    have him : w*oddDen a (w^2) = 0 := by
      have h := congrArg Complex.im hzero
      rw [denominator_axis] at h
      simpa using h
    rcases mul_eq_zero.mp him with hw | ho
    · subst w
      have ha5zero : a.a5 = 0 := by simpa [evenDen] using hre
      exact (ne_of_gt ha5) ha5zero
    · rw [hodd] at ho
      rcases mul_eq_zero.mp ho with hwr | hws
      · have heq := sub_eq_zero.mp hwr
        rw [heq] at hre
        exact (ne_of_lt hEr) hre
      · have heq := sub_eq_zero.mp hws
        rw [heq] at hre
        exact (ne_of_gt hEs) hre
  intro z hzero
  apply lt_of_not_ge
  intro hz
  rcases eq_or_lt_of_le hz with heq | hpos
  · have hnode : z = Complex.I*(z.im : ℂ) := by
      apply Complex.ext <;> simp [← heq]
    exact haxis z.im (hnode ▸ hzero)
  · exact hright z hpos hzero

theorem quadratic_negative_between_values {A B C α β x : ℝ} (hA : 0 ≤ A)
    (hαβ : α < β) (hαx : α < x) (hxβ : x < β)
    (hα : A * α ^ 2 - B * α + C < 0) (hβ : A * β ^ 2 - B * β + C < 0) :
    A*x^2-B*x+C < 0 := by
  have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr hxβ) hα
  have h2 := mul_neg_of_pos_of_neg (sub_pos.mpr hαx) hβ
  have h3 := mul_nonneg (mul_nonneg (mul_nonneg hA (sub_pos.mpr hαx).le)
    (sub_pos.mpr hxβ).le) (sub_pos.mpr hαβ).le
  have hresult : (β-α)*(A*x^2-B*x+C) < 0 := by nlinarith only [h1,h2,h3]
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hαβ)).mp
  simpa only [mul_zero] using hresult

theorem quadratic_positive_after {A B C β γ x : ℝ} (hA : 0 ≤ A)
    (hβγ : β < γ) (hγx : γ < x)
    (hβ : A * β ^ 2 - B * β + C < 0) (hγ : 0 < A * γ ^ 2 - B * γ + C) :
    0 < A*x^2-B*x+C := by
  have h1 := mul_pos (sub_pos.mpr hγx) (sub_pos.mpr (lt_trans hβ hγ))
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg hA (sub_pos.mpr hγx).le)
    (sub_pos.mpr hβγ).le) (sub_pos.mpr (hβγ.trans hγx)).le
  have hresult : 0 < (γ-β)*((A*x^2-B*x+C)-(A * γ ^ 2 - B * γ + C)) := by
    nlinarith only [h1,h2]
  have hdiff : A * γ ^ 2 - B * γ + C < A*x^2-B*x+C := by
    have hp : 0 < (A*x^2-B*x+C)-(A * γ ^ 2 - B * γ + C) := by
      apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hβγ)).mp
      simpa only [mul_zero] using hresult
    linarith only [hp]
  exact hγ.trans hdiff

/-- 三个固定正分隔点处的六个符号条件蕴含五次严格 Hurwitz。 -/
theorem Quintic.strictHurwitz_of_separator_signs (a : Quintic) {α β γ : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβγ : β < γ)
    (ha1 : 0 < a.a1) (ha5 : 0 < a.a5)
    (hEα : evenDen a α < 0) (hEβ : evenDen a β < 0) (hEγ : 0 < evenDen a γ)
    (hOα : 0 < oddDen a α) (hOβ : oddDen a β < 0) (hOγ : oddDen a γ < 0) :
    StrictHurwitz a.toPoly := by
  obtain ⟨r,hαr,hrβ,hr⟩ := root_between_reverse_signs
    (show Continuous (oddDen a) by unfold oddDen; fun_prop) hαβ hOα hOβ
  let s := a.a2-r
  have hodd (t : ℝ) : oddDen a t = (t-r)*(t-s) := by
    dsimp [s,oddDen] at *
    nlinarith only [hr]
  have hγs : γ < s := by
    by_contra hn
    have hp := mul_nonneg (sub_pos.mpr (hrβ.trans hβγ)).le (sub_nonneg.mpr (le_of_not_gt hn))
    rw [← hodd] at hp
    exact (not_lt_of_ge hp) hOγ
  have hEr : evenDen a r < 0 :=
    quadratic_negative_between_values ha1.le hαβ hαr hrβ hEα hEβ
  have hEs : 0 < evenDen a s :=
    quadratic_positive_after ha1.le hβγ hγs hEβ hEγ
  exact a.strictHurwitz_of_odd_roots (hα.trans hαr) ((hrβ.trans hβγ).trans hγs)
    ha5 hodd hEr hEs

/-- 整个独立系数盒的严格稳定性可由三个公共分隔点和六个端点符号核验。 -/
structure Box.StabilitySeparators (K : Box) where
  α : ℝ
  β : ℝ
  γ : ℝ
  alpha_pos : 0 < α
  alpha_lt_beta : α < β
  beta_lt_gamma : β < γ
  leading_pos : 0 < K.lower.a1
  constant_pos : 0 < K.lower.a5
  even_alpha : K.evenUpper α < 0
  even_beta : K.evenUpper β < 0
  even_gamma : 0 < K.evenLower γ
  odd_alpha : 0 < K.oddLower α
  odd_beta : K.oddUpper β < 0
  odd_gamma : K.oddUpper γ < 0

theorem Box.StabilitySeparators.robustlyHurwitz {K : Box} (S : K.StabilitySeparators) :
    K.RobustlyHurwitz := by
  intro a ha
  have hα := K.component_bounds ha S.alpha_pos.le
  have hβ := K.component_bounds ha (S.alpha_pos.trans S.alpha_lt_beta).le
  have hγ := K.component_bounds ha ((S.alpha_pos.trans S.alpha_lt_beta).trans S.beta_lt_gamma).le
  rcases ha with ⟨h1l,_,_,_,_,_,_,_,h5l,_⟩
  exact a.strictHurwitz_of_separator_signs S.alpha_pos S.alpha_lt_beta S.beta_lt_gamma
    (S.leading_pos.trans_le h1l) (S.constant_pos.trans_le h5l)
    (hα.2.1.trans_lt S.even_alpha) (hβ.2.1.trans_lt S.even_beta)
    (S.even_gamma.trans_le hγ.1) (S.odd_alpha.trans_le hα.2.2.1)
    (hβ.2.2.2.trans_lt S.odd_beta) (hγ.2.2.2.trans_lt S.odd_gamma)



namespace Counterexample


/-- 五个独立的有限闭区间；全部具有严格正宽度。 -/
def K : Box where
  lower := ⟨1,104001/100,2734/3,5454/5,1⟩
  upper := ⟨200/9,108101/100,1000001/1000,200002/5,8002/9⟩
  h1 := by norm_num
  h2 := by norm_num
  h3 := by norm_num
  h4 := by norm_num
  h5 := by norm_num

def stability : K.StabilitySeparators where
  α := 201/200
  β := 8001/200
  γ := 200001/200
  alpha_pos := by norm_num
  alpha_lt_beta := by norm_num
  beta_lt_gamma := by norm_num
  leading_pos := by norm_num [K]
  constant_pos := by norm_num [K]
  even_alpha := by norm_num [K,Box.evenUpper,Box.corner,evenDen]
  even_beta := by norm_num [K,Box.evenUpper,Box.corner,evenDen]
  even_gamma := by norm_num [K,Box.evenLower,Box.corner,evenDen]
  odd_alpha := by norm_num [K,Box.oddLower,Box.corner,oddDen]
  odd_beta := by norm_num [K,Box.oddUpper,Box.corner,oddDen]
  odd_gamma := by norm_num [K,Box.oddUpper,Box.corner,oddDen]

theorem robustlyHurwitz : K.RobustlyHurwitz := stability.robustlyHurwitz

def denominator : Fin 6 → Quintic :=
  ![K.corner .ll,K.corner .ul,K.corner .uu,K.corner .lu,K.corner .lu,K.corner .lu]

/-- 这里列出的是平方频率 t=ω²。 -/
def frequency : Fin 6 → ℝ := ![1/40,9/10,42,400,900,100000]

def weight : Fin 6 → ℝ :=
  ![2001510813470376083043278683598175556546639440000000000,
    543949205654149937433957818774232710731666005885000000,
    470783397245322144839609584278811148755419565582500,
    54399591669531358816322841606268878892642122009,
    896718388399776315549335340063443114359033780976,
    665814696984314595031379663022847773397]


theorem strict_widths :
    K.lower.a1 < K.upper.a1 ∧ K.lower.a2 < K.upper.a2 ∧
    K.lower.a3 < K.upper.a3 ∧ K.lower.a4 < K.upper.a4 ∧ K.lower.a5 < K.upper.a5 := by
  norm_num [K]

theorem denominator_mem (i : Fin 6) : K.Contains (denominator i) := by
  fin_cases i <;> first
    | exact K.corner_mem .ll
    | exact K.corner_mem .ul
    | exact K.corner_mem .uu
    | exact K.corner_mem .lu

theorem frequency_nonnegative (i : Fin 6) : 0 ≤ frequency i := by
  fin_cases i <;> norm_num [frequency]

theorem weight_positive (i : Fin 6) : 0 < weight i := by
  fin_cases i <;> norm_num [weight]

/-- 对任意五个实系数成立的精确线性恒等式，是不存在性证书的核心。 -/
theorem weighted_cross_eq_zero (v : LowerVector) :
    (∑ i, weight i*lowerCross (denominator i) v (frequency i)) = 0 := by
  norm_num [denominator,frequency,weight,K,Box.corner,lowerCross,lowerEven,lowerOdd,
    evenDen,oddDen,Fin.sum_univ_succ]
  ring

theorem finite_cross_witness (v : LowerVector) :
    ∃ i : Fin 6, lowerCross (denominator i) v (frequency i) ≤ 0 := by
  classical
  by_contra hnone
  push Not at hnone
  have hsum : 0 < ∑ i, weight i*lowerCross (denominator i) v (frequency i) :=
    Finset.sum_pos (fun i _ => mul_pos (weight_positive i) (hnone i)) Finset.univ_nonempty
  rw [weighted_cross_eq_zero] at hsum
  exact (lt_irrefl 0) hsum

/-- 任意次数至多四的分子，都会在这六个固定分母/频率对之一失去严格正性。 -/
theorem frequency_witness (p : ℝ[X]) (hdegree : p.natDegree ≤ 4) :
    ∃ i : Fin 6,
      (value p (Complex.I*(Real.sqrt (frequency i) : ℂ))/
        value (denominator i).toPoly (Complex.I*(Real.sqrt (frequency i) : ℂ))).re ≤ 0 := by
  let v : LowerVector := fun i => p.coeff i.val
  have hv : lowerPolynomial v = p := lowerPolynomial_of_coefficients hdegree
  obtain ⟨i,hi⟩ := finite_cross_witness v
  refine ⟨i,?_⟩
  have hratio := lower_real_ratio (denominator i) v (Real.sqrt (frequency i))
  rw [hv,Real.sq_sqrt (frequency_nonnegative i)] at hratio
  rw [hratio]
  exact div_nonpos_of_nonpos_of_nonneg hi (Complex.normSq_nonneg _)

/-- 反例分母属于该独立系数区间族，且在所给有限实频率处非零。 -/
theorem failure_witness (b : ℝ[X]) (hdegree : b.natDegree ≤ 4) :
    ∃ a : Quintic, K.Contains a ∧ ∃ ω : ℝ,
      value a.toPoly (Complex.I * (ω : ℂ)) ≠ 0 ∧
      (value b (Complex.I * (ω : ℂ)) /
        value a.toPoly (Complex.I * (ω : ℂ))).re ≤ 0 := by
  obtain ⟨i, hi⟩ := frequency_witness b hdegree
  refine ⟨denominator i, denominator_mem i, Real.sqrt (frequency i), ?_, hi⟩
  intro hz
  have h := robustlyHurwitz (denominator i) (denominator_mem i)
    (Complex.I * (Real.sqrt (frequency i) : ℂ)) hz
  simp at h

/-- 所有次数至多四的公共分子均不存在；不预设分子首一或稳定。 -/
theorem no_common_degree_le_four :
    ¬ ∃ p : ℝ[X], p.natDegree ≤ 4 ∧
      ∀ a : Quintic, K.Contains a → FrequencyWSPR p a.toPoly := by
  rintro ⟨p,hdegree,hfrequency⟩
  obtain ⟨i,hi⟩ := frequency_witness p hdegree
  exact (not_lt_of_ge hi) (hfrequency _ (denominator_mem i) (Real.sqrt (frequency i)))

theorem no_common_quartic : ¬ K.HasCommonWSPR := by
  rintro ⟨p,hdegree,hfrequency⟩
  exact no_common_degree_le_four ⟨p,hdegree.le,hfrequency⟩

end Counterexample


theorem exists_robustlyHurwitz_no_common_quartic :
    ∃ K : Box, K.RobustlyHurwitz ∧ ¬ K.HasCommonWSPR :=
  ⟨Counterexample.K,Counterexample.robustlyHurwitz,Counterexample.no_common_quartic⟩

theorem not_mainStatement : ¬ MainStatement := by
  intro h
  exact Counterexample.no_common_quartic (h Counterexample.K Counterexample.robustlyHurwitz)

/-- 原问题的否定答案；结论更强，排除所有次数至多四的实分子。
五个区间均严格非退化，并显式保证失败频率处的分母不为零。 -/
theorem counterexample_with_finite_witness :
    ∃ K : Box,
      (K.lower.a1 < K.upper.a1 ∧ K.lower.a2 < K.upper.a2 ∧
        K.lower.a3 < K.upper.a3 ∧ K.lower.a4 < K.upper.a4 ∧ K.lower.a5 < K.upper.a5) ∧
      (∀ a : Quintic, K.Contains a →
        ∀ z : ℂ, Polynomial.aeval z a.toPoly = 0 → z.re < 0) ∧
      ∀ b : ℝ[X], b.natDegree ≤ 4 →
        ∃ a : Quintic, K.Contains a ∧ ∃ ω : ℝ,
          Polynomial.aeval (Complex.I * (ω : ℂ)) a.toPoly ≠ 0 ∧
          (Polynomial.aeval (Complex.I * (ω : ℂ)) b /
            Polynomial.aeval (Complex.I * (ω : ℂ)) a.toPoly).re ≤ 0 := by
  exact ⟨Counterexample.K, Counterexample.strict_widths,
    Counterexample.robustlyHurwitz, Counterexample.failure_witness⟩


end

end SPR.IntervalQuinticN5_3

#print axioms SPR.IntervalQuinticN5_3.Counterexample.robustlyHurwitz
#print axioms SPR.IntervalQuinticN5_3.Counterexample.weighted_cross_eq_zero
#print axioms SPR.IntervalQuinticN5_3.Counterexample.frequency_witness
#print axioms SPR.IntervalQuinticN5_3.Counterexample.no_common_degree_le_four
#print axioms SPR.IntervalQuinticN5_3.not_mainStatement
#print axioms SPR.IntervalQuinticN5_3.counterexample_with_finite_witness
