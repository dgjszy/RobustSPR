import SPR.N5.FixedFirst.Embed
import SPR.N5.Saturation.Polynomial

/-!
# Recovering the physical coefficients of the sextic

The last two entries have a prescribed ratio. The independent width
of the fifth coefficient is included in the denominator of the shear.
-/

namespace SPR.N5.Saturation

open Polynomial General General.WideBoxes General.RadiusBound Proper FixedFirst

noncomputable section

variable {K : RawBox 5} (S : Cuts K) (k : ℝ)

def linear (A : FixedFirst.Frame) :=
  A.R + A.δ + (A.R + 1) * A.x + A.v * (1 - A.τ) + A.A * A.J * A.h

def leading (A : FixedFirst.Frame) := A.R + 1 + A.A * A.J

/-- The ascending coefficients are independent of the actual denominator. -/
def coefficients : Fin 7 → ℝ :=
  let A := rawSource S
  ![K.upper 5 * S.l * A.physical k 0,
    K.upper 4 * (1 + A.J) * k * A.h,
    K.upper 5 * (k * linear A + A.x * (A.R + A.δ) - A.gainSum * (A.x + A.z + A.x * A.z)),
    K.upper 4 * (1 + A.J) * (k + A.h) / S.l,
    K.upper 5 * (k * leading A + linear A - A.gainSum * (1 + A.x + A.z)) / S.l,
    K.upper 4 * (1 + A.J) / S.l^2,
    K.upper 5 * A.b / S.l^2]

def sextic : ℝ[X] := polynomial (n := 6) (coefficients S k)

theorem coeffs (i : Fin 7) : (sextic S k).coeff i = coefficients S k i :=
  polynomial_coeff (n := 6) _ i

theorem fifth : 0 < (sextic S k).coeff 5 :=
  (coeffs S k 5).symm ▸ div_pos (mul_pos (upper_pos K 4)
    (add_pos_of_pos_of_nonneg zero_lt_one (rawSource S).gain)) (sq_pos_of_pos S.hl)

theorem sixth : 0 < (sextic S k).coeff 6 :=
  (coeffs S k 6).symm ▸ div_pos (mul_pos (upper_pos K 5)
    (rawSource S).bp) (sq_pos_of_pos S.hl)

theorem degree : (sextic S k).natDegree = 6 :=
  (polynomial_degree_le _).antisymm (le_natDegree_of_ne_zero (sixth S k).ne')

theorem saturated :
    (sextic S k).coeff 6 * K.upper 4 = (sextic S k).coeff 5 * K.lower 5 := by
  let A := rawSource S
  have h₅ : (sextic S k).coeff 5 = K.upper 4 * (1 + A.J) / S.l^2 := coeffs S k 5
  have h₆ : (sextic S k).coeff 6 = K.upper 5 * A.b / S.l^2 := coeffs S k 6
  have hl := S.hl
  have h₄ := upper_pos K 4
  have hu := upper_pos K 5
  have h₅' := K.positive 5
  rw [h₅, h₆, FixedFirst.Frame.b, show A.B = K.upper 5 / K.lower 5 by rfl]
  field_simp

private theorem expand (A : FixedFirst.Frame) (t : ℝ) (k : ℝ) :
    A.physical k t = A.physical k 0 -
      t * (k * linear A + A.x * (A.R + A.δ) - A.gainSum * (A.x + A.z + A.x * A.z)) +
      t^2 * (k * leading A + linear A - A.gainSum * (1 + A.x + A.z)) - t^3 * A.b := by
  unfold Frame.physical Frame.cubic Frame.quadratic FixedFirst.Frame.P FixedFirst.Frame.E
  unfold leading linear Frame.gainSum FixedFirst.Frame.y FixedFirst.Frame.j
  ring

set_option maxHeartbeats 700000 in
-- Expand the seven physical coefficients and their frequency scales.
/-- The exact even and odd numerators in the normalized squared frequency. -/
theorem axes (u : ℝ) :
    let A := rawSource S
    (evenAxis (sextic S k)).eval u = K.upper 5 * S.l * A.physical k (u / S.l) ∧
    (oddAxis (sextic S k)).eval u = K.upper 4 * (1 + A.J) * A.quadratic k (u / S.l) := by
  let A := rawSource S
  have hd := degree S k
  let b := sextic S k
  have he : (evenAxis b).natDegree < 4 := Nat.lt_succ_of_le (evenAxis_degree_le hd.le)
  have ho : (oddAxis b).natDegree < 3 := Nat.lt_succ_of_le (oddAxis_degree_le hd.le)
  have hl := S.hl
  dsimp only
  rw [eval_eq_sum_range' he, eval_eq_sum_range' ho]
  norm_num [Finset.sum_range_succ, coeff_evenAxis, coeff_oddAxis]
  have hc₀ : b.coeff 0 = coefficients S k 0 := coeffs S k 0
  have hc₁ : b.coeff 1 = coefficients S k 1 := coeffs S k 1
  have hc₂ : b.coeff 2 = coefficients S k 2 := coeffs S k 2
  have hc₃ : b.coeff 3 = coefficients S k 3 := coeffs S k 3
  have hc₄ : b.coeff 4 = coefficients S k 4 := coeffs S k 4
  have hc₅ : b.coeff 5 = coefficients S k 5 := coeffs S k 5
  have hc₆ : b.coeff 6 = coefficients S k 6 := coeffs S k 6
  rw [hc₀, hc₁, hc₂, hc₃, hc₄, hc₅, hc₆, expand]
  simp [coefficients, Frame.quadratic]
  constructor <;> field_simp <;> ring

end
end SPR.N5.Saturation
