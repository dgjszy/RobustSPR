import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Residual factors for the two early contacts

After the middle squared factors and the physical coordinate have been
removed, only the lower tangent bound between the two early nodes matters.
We propagate it through any later squared factor. The base residual is
affine divided by the physical coordinate, including the constant case.
-/

namespace SPR.N8.Early

open Polynomial

noncomputable section

/-- The logarithmic slope at a and the one-sided tangent comparison at b. -/
structure Residual (a b : ℝ) (g : ℝ → ℝ) (j : ℝ) : Prop where
  pos : 0 < g a
  slope : 0 ≤ j
  diff : HasDerivAt g (g a * (-j)) a
  chord : 1 - (b - a) * j < g b / g a

variable {a b : ℝ} {g : ℝ → ℝ} {j : ℝ}

/-- A positive intercept suffices, with no lower bound on the leading
coefficient other than nonnegativity. -/
theorem affine {m d : ℝ} (ha : 0 < a) (hab : a < b) (hm : 0 ≤ m) (hd : 0 < d) :
    ∃ j, Residual a b (fun t ↦ (m*t + d)/t) j := by
  have hb := ha.trans hab
  have hp : 0 < m*a + d := by positivity
  refine ⟨d / (a * (m*a + d)), by positivity, by positivity, ?_, ?_⟩
  · have hf : HasDerivAt (fun x : ℝ ↦ m*x+d) (m*1) a :=
      ((hasDerivAt_id a).const_mul m).add_const d
    have h := hf.div (hasDerivAt_id' a) ha.ne'
    convert h using 1
    field_simp
    ring
  · have he : (m*b+d)/b / ((m*a+d)/a) - (1-(b-a)*(d/(a*(m*a+d)))) =
        d*(b-a)^2/(a*b*(m*a+d)) := by
      field_simp
      ring
    apply sub_pos.mp
    rw [he]
    have h := sub_pos.mpr hab
    positivity

/-- Appending a double contact to the right preserves the strict comparison. -/
theorem Residual.square (h : Residual a b g j) (hab : a < b) {w : ℝ} (hw : b < w) :
    Residual a b (fun t ↦ g t * (w - t)^2) (j + 2 / (w-a)) := by
  have hw₁ := sub_pos.mpr (hab.trans hw)
  have hw₂ := sub_pos.mpr hw
  refine ⟨mul_pos h.pos (sq_pos_of_pos hw₁), add_nonneg h.slope (by positivity), ?_, ?_⟩
  · have hf : HasDerivAt (fun x : ℝ ↦ w-x) (-1) a := (hasDerivAt_id a).const_sub w
    have hh := h.diff.mul (hf.pow 2)
    convert hh using 1
    norm_num
    field_simp
    ring
  · let x := (b-a)/(w-a)
    let r := (b-a)*j
    have hx : 0 < x := div_pos (sub_pos.mpr hab) hw₁
    have hx' : x < 1 := (div_lt_one hw₁).mpr (sub_lt_sub_right hw _)
    have hr : 0 ≤ r := mul_nonneg (sub_pos.mpr hab).le h.slope
    have he : (w-b)/(w-a) = 1-x := by dsimp [x]; field_simp; ring
    have hf : 1 - (b-a)*(j + 2/(w-a)) = 1-r-2*x := by dsimp [x,r]; ring
    rw [hf, mul_div_mul_comm, ← div_pow, he]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right h.chord (sq_pos_of_pos (sub_pos.mpr hx')))
    change 1 - r - 2*x ≤ (1-r)*(1-x)^2
    have ht := mul_nonneg hr (mul_nonneg hx.le (show 0 ≤ 2-x by linarith))
    linarith only [ht,sq_nonneg x]

end
end SPR.N8.Early
