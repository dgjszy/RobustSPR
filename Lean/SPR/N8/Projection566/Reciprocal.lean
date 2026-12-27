import SPR.N8.Projection566.Corner

/-!
# A common reciprocal bound for the three caps on the fourth contact
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

def w := 1 / P.gap
def bend := P.w / (1 - P.N)
def side := P.σ * (P.g - P.e)
def margin := P.g * (1 - P.σ) - P.side * (P.a / (1 - P.a))

theorem wp : 0 < P.w := one_div_pos.mpr P.gap_pos
theorem side_pos : 0 < P.side := mul_pos P.σp (sub_pos.mpr (P.e1.trans P.g1))

theorem margin_eq : P.margin = P.β * ((1 + P.u) * P.side) := by
  have he := P.side_pos
  have hu := P.up
  unfold β margin
  rw [show P.σ * (P.g - P.e) = P.side from rfl]
  field_simp

theorem margin_pos : 0 < P.margin := by
  rw [P.margin_eq]
  exact mul_pos (P.gap_pos.trans P.cap) (mul_pos (add_pos zero_lt_one P.up) P.side_pos)

theorem sharp : (1 + P.u) * P.side / P.margin ≤ P.w := by
  rw [w, div_le_div_iff₀ P.margin_pos P.gap_pos, P.margin_eq]
  rw [one_mul, mul_comm _ P.gap]
  exact mul_le_mul_of_nonneg_right P.cap.le (mul_pos (add_pos zero_lt_one P.up) P.side_pos).le

theorem linear_w : P.o ≤ P.w := (le_div_iff₀ P.gap_pos).mpr P.small.le
theorem height_w : 1 - P.c ≤ P.w := (le_div_iff₀ P.gap_pos).mpr P.gap_loss.le

theorem bend_eq : P.bend = (1 - P.g * P.D) / (P.D - P.N) := by
  have hg := sub_pos.mpr P.gD
  have hn := sub_pos.mpr P.N1
  have hd := sub_pos.mpr (P.NX.trans P.XD)
  unfold bend w gap
  field_simp

theorem bend_pos : 0 < P.bend := div_pos P.wp (sub_pos.mpr P.N1)

theorem bend_low : P.bend ≤ 1 / P.distance := by
  rw [bend, w, show 1 / P.gap / (1 - P.N) =
    1 / (P.gap * (1 - P.N)) by simp [div_eq_mul_inv, mul_comm]]
  exact one_div_le_one_div_of_le P.dp P.distance_bound.le

theorem edge_high :
    P.main * (P.H / P.M) * ((P.I - P.X) / (1 - P.X)) * (P.g + P.bend) <
      P.q * P.M := by
  have hr : P.g + P.bend < (1 - P.g * P.X) / (P.D - P.X) := by
    rw [P.bend_eq]
    have hi := div_lt_div_of_pos_left (sub_pos.mpr P.gD) (sub_pos.mpr P.XD)
      (sub_lt_sub_left P.NX P.D)
    apply (add_lt_add_right hi P.g).trans_eq
    rw [eq_div_iff (sub_pos.mpr P.XD).ne', add_mul, div_mul_cancel₀ _ (sub_pos.mpr P.XD).ne']
    ring
  apply (mul_lt_mul_of_pos_left hr (mul_pos (mul_pos P.main_pos (div_pos P.Hp P.Mp))
    (div_pos (sub_pos.mpr P.XI) (sub_pos.mpr P.X1)))).trans
  have hm := P.Mp
  convert mul_lt_mul_of_pos_right P.cancel hm using 1
  field_simp

end Profile

end
end SPR.N8.Projection566
