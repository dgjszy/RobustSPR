import SPR.N9.Ratio.Cubic

/-!
# Increasing secant slopes in the two cubic charts

The direct chart uses L(t)/t. The reciprocal chart uses t² L(1/t).
Both are an inverse term, an affine term and a quadratic term with
nonnegative outer coefficients.
-/

namespace SPR.N9.Mirror

open Polynomial Ratio

noncomputable section

def slope (g : ℝ → ℝ) (a b : ℝ) := (g b - g a) / (b - a)

/-- Componentwise monotonicity of secant slopes, including shared endpoints. -/
def Ordered (g : ℝ → ℝ) : Prop :=
  ∀ {a b c d : ℝ}, 0 < a → a < b → 0 < c → c < d → a ≤ c → b ≤ d →
    slope g a b ≤ slope g c d

variable {g : ℝ → ℝ} {a b c d : ℝ} {P : ℝ[X]}

theorem slope_mul (g : ℝ → ℝ) (h : a < b) : (b - a) * slope g a b = g b - g a :=
  mul_div_cancel₀ _ (sub_pos.mpr h).ne'

theorem ordered_of_form {A B C D : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D)
    (he : ∀ t : ℝ, 0 < t → g t = A / t + B + C * t + D * t ^ 2) : Ordered g := by
  have hs {x y : ℝ} (hx : 0 < x) (hy : x < y) :
      slope g x y = C + D * (x + y) - A / (x * y) := by
    have h := hx.trans hy
    unfold slope
    rw [he x hx,he y h]
    field_simp [(sub_pos.mpr hy).ne']
    ring
  intro a b c d ha' hab hc hcd hac hbd
  rw [hs ha' hab,hs hc hcd]
  exact sub_le_sub (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add hac hbd) hd) _)
    (div_le_div_of_nonneg_left ha (mul_pos ha' (ha'.trans hab))
      (mul_le_mul hac hbd (ha'.trans hab).le hc.le))

theorem direct (h : Sheet P 3) : Ordered (fun t ↦ P.eval t / t) := by
  apply ordered_of_form (B := P.coeff 1) (C := P.coeff 2) h.outer.1 h.outer.2
  intro t ht
  rw [h.cubic]
  field_simp

theorem reciprocal (h : Sheet P 3) : Ordered (fun t ↦ t ^ 2 * P.eval t⁻¹) := by
  apply ordered_of_form (B := P.coeff 2) (C := P.coeff 1) h.outer.2 h.outer.1
  intro t ht
  rw [h.cubic]
  field_simp
  ring

end
end SPR.N9.Mirror

