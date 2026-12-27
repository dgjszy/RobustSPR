import SPR.N9.Spur.Wide

/-!
# Pricing the two ends of the quartic at its actual nodes
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


variable {B : Data} (I : Interp B)


private theorem interpolate (t : ℝ) :
    ∑ i ∈ Finset.range 5, B.D.coeff i * t ^ i =
      I.ω * (t * (t - I.β) * B.V t - I.ζ * ((t + I.ρ) * (t - I.Ω) * B.U t)) := by
  rw [← I.gap]
  exact (eval_eq_sum_range' (x := t) (p := B.D)
    (show B.D.natDegree < 5 from Nat.lt_succ_of_le B.dw.degree)).symm

theorem top : B.D.coeff 4 = I.ω * (1 - I.ζ) := by
  have h := interpolate I
  norm_num [Finset.sum_range_succ,Layout.U,Layout.V] at h
  linarith only [h 0,h 1,h (-1),h 2,h (-2)]

theorem linear : B.D.coeff 1 =
    I.ω * (I.ζ * I.Ω * B.u * B.v - I.β * B.x * B.y - I.fee * (B.u + B.v) -
      I.ζ * I.ρ * B.u * B.v) := by
  have h := interpolate I
  norm_num [Finset.sum_range_succ,Layout.U,Layout.V] at h
  unfold Interp.fee
  linarith only [h 1,h (-1),h 2,h (-2)]

theorem bottom : B.D.coeff 0 = I.ω * (B.u * B.v * I.fee) := by
  have h := I.fee_value
  rw [eval_eq_sum_range' (x := (0 : ℝ)) (p := B.D)
    (show B.D.natDegree < 5 from Nat.lt_succ_of_le B.dw.degree)] at h
  norm_num [Finset.sum_range_succ] at h
  exact h

theorem atU : B.D.eval B.u = I.ω * (B.u * (B.u - I.β) * (B.y - B.u) * (B.x - B.u)) := by
  rw [I.gap,Layout.V,Layout.U]
  ring

theorem firstCost : I.fee * B.v ≤ (B.u - I.β) * (B.y - B.u) * (B.x - B.u) := by
  have h := B.dw.mono (le_refl 0) B.upos.le
  rw [I.fee_value,atU I] at h
  apply le_of_mul_le_mul_left _ (mul_pos I.wp B.upos)
  linarith only [h]

end
end SPR.N9.Spaced

