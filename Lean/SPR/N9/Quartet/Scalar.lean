import Mathlib.Tactic

/-!
# Scalar form of the transported derivative and value tests
-/

namespace SPR.N9.Quartet

noncomputable section


namespace Scalar

def cost (m k q e D : ℝ) := (1 + 2 * q) * e - q - k * D / m

def lhs (m p k q e D R a j : ℝ) :=
  (1 + a) * (2 * (e - q) - (2 - k) / p + a * (1 + j)) -
    (1 + k / m) * R ^ 2 * (a / (1 + a)) + ((2 - k) + k / m) / m * R ^ 2 -
    2 * (1 + k / m) * R * cost m k q e D

def budget (m k q e D R a : ℝ) :=
  R ^ 2 * (1 - 1 / m + a / (1 + a)) + 2 * R * cost m k q e D

def slope (m p k q : ℝ) := (k ^ 2 * (1 + q) + (2 - k) * m * q + m) / (m * p)

def first (m p k q : ℝ) := (1 + 2 * q) * (2 * (m / p) + k / p)

def second (m p k q : ℝ) := q / (1 + q) * (k * (1 + q) / p + (3 * q + 2) * (m / p))

def last (m p k q : ℝ) :=
  2 * q ^ 2 * (m / p) / ((1 + q) * (1 + 2 * q)) * (k / p + 2 * q + m / p + 1)

theorem flat {m p k q e D r : ℝ} (hm : 0 < m) (hp : p = m + 1)
    (hq : 0 < q) (hd : D = m / p * r + (e - 1) * (1 + q)) :
    lhs m p k q e D (m / p * r) (2 * q) 0 =
      first m p k q * (1 - r) ^ 2 + 2 * second m p k q * r * (1 - r) + last m p k q * r ^ 2 +
        2 * D / (1 + q) * ((1 + 2 * q) * (1 - r) + slope m p k q * r) := by
  have he : e = 1 + (D - m / p * r) / (1 + q) := by
    rw [hd,add_sub_cancel_left,mul_div_cancel_right₀ _ (add_pos zero_lt_one hq).ne']
    ring
  rw [he,hp]
  unfold lhs cost first second last slope
  field_simp
  ring

end Scalar

end
end SPR.N9.Quartet

