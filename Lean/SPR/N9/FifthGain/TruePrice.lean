import SPR.N9.FifthGain.PaidPole
import SPR.N9.FifthGain.Quarter

/-!
# Evaluate the square estimate at the true physical pole

The same even block supplies the price at zero and the displaced price.
The reflected argument is P/K, not P/z.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

private theorem shift_factor {x t k : ℝ} (hk : 0 < k) (hx : 0 < x) :
    1 - k / x * (t / k) = (x - t) / x := by
  field_simp

theorem true_price : (E M).scale.flip.price (P M / K M) = V M (P M) := by
  have hk : 0 < K M := (E M).kp
  have hn : 0 < N M := (E M).np
  have hg : 0 < γ M := (E M).gp
  have hd : 0 < δ M := (E M).dp
  have hκ := (E M).κp
  have h₁ := sub_pos.mpr ((Pu M).trans (uK M))
  have h₂ := sub_pos.mpr (((Pu M).trans (uK M)).trans (kn M))
  unfold Scale.price
  rw [show (E M).scale.flip.p = V M 0 from (zero M).symm]
  change V M 0 * (1 - K M / δ M * (P M / K M)) * (1 - K M / γ M * (P M / K M)) /
    ((1 - K M / N M * (P M / K M)) * (1 - P M / K M)) = V M (P M)
  rw [shift_factor hk hd,shift_factor hk hg,shift_factor hk hn,
    show 1 - P M / K M = (K M - P M) / K M by rw [sub_div,div_self hk.ne']]
  simp only [V,sub_zero]
  field_simp

theorem pole_square :
    4 * V M (P M) * (1 - P M / K M) <
      V M 0 * (2 - P M / z M - R M / z M + (1 - P M / K M))^2 := by
  have hz : 0 < z M := (E M).ip
  have he : (E M).scale.x * (E M).scale.L.s = P M / K M := by
    change z M / K M * (P M / z M) = P M / K M
    field_simp
  have hh := square_at_pole (E M).valid (zero_input M)
  rw [he,true_price] at hh
  rw [zero,show 2 - P M / z M - R M / z M + (1 - P M / K M) =
    3 - P M / z M - P M / K M - R M / z M by ring]
  exact hh

end SPR.N9.FifthGain
end
