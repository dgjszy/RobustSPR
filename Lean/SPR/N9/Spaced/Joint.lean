import SPR.N9.Spaced.Weights

/-!
# A joint price from the first, second and last coefficients
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


variable {B : Data} (I : Interp B)


def price := I.Ω * B.u * B.v - I.β * B.x * B.y
def base := (B.v - I.β) * (B.y - B.v) * (B.x - B.v)

theorem twoPrices :
    I.fee * B.u + (1 - I.ζ) * B.v ^ 3 ≤ base I ∧
    I.ζ * I.Ω * B.u * B.v - I.β * B.x * B.y + (1 - I.ζ) * B.v ^ 3 ≤
      base I + I.fee * B.v + I.ζ * I.ρ * B.u * B.v := by
  have h := I.atV
  rw [eval_eq_sum_range' (x := B.v) (p := B.D)
    (show B.D.natDegree < 5 from Nat.lt_succ_of_le B.dw.degree)] at h
  norm_num [Finset.sum_range_succ,bottom I,top I] at h
  have h₁ := mul_nonneg (B.dw.coeff 1) B.vpos.le
  have h₂ := mul_nonneg (B.dw.coeff 2) (sq_nonneg B.v)
  have h₃ := mul_nonneg (B.dw.coeff 3) (pow_pos B.vpos 3).le
  unfold base
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos I.wp B.vpos)
    linarith only [h,h₁,h₂,h₃]
  rw [linear I] at h
  apply le_of_mul_le_mul_left _ (mul_pos I.wp B.vpos)
  linarith only [h,h₂,h₃]

theorem totals (hu : B.v < 2 * B.u) :
    I.ζ * I.Ω * B.u * B.v - I.β * B.x * B.y + 4 * (1 - I.ζ) * B.v ^ 3 ≤ 4 * base I := by
  have hf := mul_lt_mul_of_pos_left hu I.fee_pos
  have hg : I.ζ * I.ρ * B.u * B.v < I.fee * B.u := by
    rw [Interp.fee]
    linarith only [mul_lt_mul_of_pos_left I.vo (mul_pos (mul_pos I.zp I.rp) B.upos)]
  obtain ⟨h₁,h₂⟩ := twoPrices I
  linarith only [hf,hg,h₁,h₂]

end
end SPR.N9.Spaced

