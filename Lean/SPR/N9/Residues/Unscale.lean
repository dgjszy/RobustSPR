import Mathlib.Tactic

/-!
# Cancellation of the common reversal factor and the four true powers
-/
namespace SPR.N9.Residues
noncomputable section

variable {a q s j k n r l f g : ℝ}

theorem invert_factors (ha : 0 < a) (hq : 0 < q)
    (hs : 0 < s) (hj : 0 < j) (hk : 0 < k) (hn : 0 < n) (hr : 0 < r)
    (hl : 0 < l) (hg : 0 < g) (f : ℝ) :
    (a / q / s) * (a / q / j) * (a / q / k) * (a / q / n) * (a / q / r) *
      (a⁻¹ ^ 4 * f) / ((a / q / l) * (q⁻¹ ^ 4 * g)) =
      l * f / (s * j * k * n * r * g) := by
  field_simp

theorem amplitude_identity {w c d h m u b z x y : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hn : 0 < n) (hr : 0 < r)
    (hc : 0 < c) (hd : 0 < d) (hu : 0 < u) (hg : 0 < g) (hq : 0 < q)
    (hw : 0 < w) (hb : 0 < b) (hy : y ≠ 0)
    (ha : -(b * m * h * l) * x * f + a * (-(c * d * s * z) * y) * u = 0)
    (hQ : x * g + q * y * k = 0) :
    h / d * (m * n * r * j * w * k / (c * u)) * (l * f / (s * j * w * n * r * g)) =
      a / q * (1 / b) * z := by
  field_simp
  apply mul_right_cancel₀ hy
  linear_combination g * ha + b * m * h * l * f * hQ

end
end SPR.N9.Residues
