import SPR.N9.Variance.Data
import SPR.N9.Variance.Nodes

/-!
# From the four actual weights to the shifted quadratic

The outer two rows are first combined with the leading price. The middle
weights are then read at their actual nodes. The resulting identity is
valid on the full real line.
-/

namespace SPR.N9.Variance

noncomputable section

private theorem outer_pair {k d : ℝ} (hp : 0 < k) (hk : k < 1) (hd : 0 < d)
    (p y m t : ℝ) :
    p * k / (1 + k * d) * m * ((t + d) ^ 2 / (1 + d)) +
      p * (1 - k * y) * (1 - k * t) ^ 2 / ((1 + k * d) * (1 - k)) - p =
    p * k * y / (1 + k * d) * ((1 + k) * t ^ 2 - 2 * t) +
      p * k / (1 + k * d) * (m - 1) * ((t + d) ^ 2 / (1 + d)) +
      (p * k * (1 - y) / ((1 + d) * (1 - k)) -
        p * k * y / (1 + k * d) * d / (1 + d)) * (1 - t) ^ 2 := by
  have h₁ := sub_pos.mpr hk
  field_simp
  ring

namespace Data

variable (S : Data)

theorem one_add_d : 1 + S.d = (S.u - S.a) / (S.u - S.b) := by
  have := sub_pos.mpr S.bu
  unfold d
  field_simp
  ring

theorem one_add_kd : 1 + S.k * S.d = (1 - S.a) / (1 - S.b) := by
  have h₁ := sub_pos.mpr S.bu
  have h₂ := sub_pos.mpr S.bl
  unfold k d
  field_simp
  ring

theorem one_sub_k : 1 - S.k = (1 - S.u) / (1 - S.b) := by
  have h₁ := sub_pos.mpr S.bl
  unfold k
  field_simp
  ring

theorem one_sub_y : 1 - S.y = (S.u - S.x) / (S.u - S.b) := by
  have h₁ := sub_pos.mpr S.bu
  unfold y
  field_simp
  ring

theorem A_eq : S.p * S.k / (1 + S.k * S.d) = S.A := by
  rw [S.one_add_kd]
  have h₁ := sub_pos.mpr S.bl
  unfold k A
  field_simp

theorem J_eq : S.p * S.k * S.y / (1 + S.k * S.d) = S.J := by
  rw [S.one_add_kd]
  have h₁ := sub_pos.mpr S.bl
  have h₂ := sub_pos.mpr S.bu
  unfold k y J
  field_simp

theorem outer_right :
    S.p * S.k * (1 - S.y) / ((1 + S.d) * (1 - S.k)) - S.J * S.d / (1 + S.d) =
    (S.p * (S.u - S.x) * (S.u - S.b) / (1 - S.u) - S.J * (S.b - S.a)) /
      (S.u - S.a) := by
  rw [S.one_add_d, S.one_sub_k, S.one_sub_y]
  have h₁ := sub_pos.mpr S.bl
  have h₂ := sub_pos.mpr S.bu
  unfold k d
  field_simp

def centre (t : ℝ) := S.b + (S.u - S.b) * t

theorem first (t : ℝ) :
    S.p * (S.b - S.a) * S.a / (S.a - S.p * S.x / 1 * S.b) *
      (S.a - S.centre t) ^ 2 / ((S.b - S.a) * (S.u - S.a) * (1 - S.a)) =
      S.A * S.m * ((t + S.d) ^ 2 / (1 + S.d)) := by
  rw [S.one_add_d]
  have h₁ := sub_pos.mpr S.ab
  have h₂ := sub_pos.mpr S.bu
  have h₃ := S.bp
  have h₄ := sub_pos.mpr S.pa
  have h₅ := sub_pos.mpr S.al
  have h₆ := sub_pos.mpr S.au
  have he : S.m = S.a / (S.a - S.p * S.x * S.b) := by
    unfold m α P
    rw [div_sub' h₃.ne', mul_comm S.b (S.p * S.x)]
    field_simp
  rw [he]
  unfold A d centre
  field_simp
  ring

theorem second (t : ℝ) :
    S.b * (1 - S.b) / (S.x - S.b) * (1 - S.z * S.b / 1) *
      (S.b - S.centre t) ^ 2 / ((S.b - S.a) * (S.u - S.b) * (1 - S.b)) =
    S.B * t ^ 2 := by
  have h₁ := sub_pos.mpr S.ab
  have h₂ := sub_pos.mpr S.bu
  have h₃ := S.bp
  have h₄ := sub_pos.mpr S.bl
  have he : S.θ = (S.b - S.a) / S.b := by
    unfold θ α
    field_simp
  rw [B, he]
  unfold y centre
  field_simp
  ring

theorem third (t : ℝ) :
    S.u * (1 - S.u) / (S.u - S.b) * (1 - S.z * S.u / 1) *
      (S.u - S.centre t) ^ 2 / ((S.u - S.a) * (S.u - S.b) * (1 - S.u)) =
    S.u * (1 - S.z * S.u) / (S.u - S.a) * (1 - t) ^ 2 := by
  have h₁ := sub_pos.mpr S.bu
  have h₂ := sub_pos.mpr S.ul
  unfold centre
  field_simp
  ring

theorem fourth (t : ℝ) :
    S.p * (1 - S.x) * (1 - S.centre t) ^ 2 / ((1 - S.a) * (1 - S.b) * (1 - S.u)) =
      S.p * (1 - S.k * S.y) * (1 - S.k * t) ^ 2 / ((1 + S.k * S.d) * (1 - S.k)) := by
  rw [S.one_add_kd,S.one_sub_k]
  have h₁ := sub_pos.mpr S.bu
  have h₂ := sub_pos.mpr S.bl
  unfold k y centre
  field_simp
  ring

theorem shifted_price (t : ℝ) :
    price S.a S.b S.x S.u 1 1 S.p S.z (S.centre t) - S.p = S.chart.form t := by
  have hk : S.k < 1 := sub_pos.mp
    (S.one_sub_k.trans_gt (div_pos (sub_pos.mpr S.ul) (sub_pos.mpr S.bl)))
  have h := outer_pair S.kp hk S.dp S.p S.y S.m t
  rw [S.A_eq,S.J_eq,S.outer_right] at h
  unfold price four
  rw [S.first,S.second,S.third,S.fourth]
  change _ = S.J * ((1 + S.k) * t ^ 2 - 2 * t) +
    S.A * (S.m - 1) * ((t + S.d) ^ 2 / (1 + S.d)) +
    S.B * t ^ 2 + S.C * (1 - t) ^ 2
  unfold C
  linear_combination h

end Data

end
end SPR.N9.Variance

