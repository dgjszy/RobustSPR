import SPR.N9.Triangle.Test

/-!
# Removing the homogeneous factors in the triangle test

Only the last summand contains a variable denominator. The product
multiplying the real inequality is strictly positive on both triangles,
including the shared edge.
-/

noncomputable section
namespace SPR.N9.Triangle

@[simp] theorem lit_R (i : ℕ) : (Layer.lit i : ℝ) = (i : ℝ) := rfl

def bill (A B Q y m c R P : ℝ) :=
  A * B + (A * Q + y) * (1 - c) + m * c +
    m * c * R * (A + y * (1 - P)) / (1 - y * (1 - P))

variable {W R P t N A Y C M : ℝ}

theorem price (hw : 0 < W) (hr : R < W) (ht : 0 ≤ t)
    (hj : 0 < (W - R) * W * W - Y * (W - P))
    (hh : 0 ≤ poly W R P t N A Y C M) :
    1 ≤ bill (A / (17 * (W * (1 + t)))) (t / (1 + t)) (N / ((W - R) * (1 + t)))
      (Y / ((W - R) * W)) (M / (17 * (W * (1 + t)))) (C / (W * (1 + t))) (R / W) (P / W) := by
  let V := 1 + t
  let U := W * V
  let H := 17 * U
  let D := W - R
  let J := D * W * W - Y * (W - P)
  have hd : 0 < D := sub_pos.mpr hr
  have hv : 0 < V := add_pos_of_pos_of_nonneg one_pos ht
  have hu : 0 < U := mul_pos hw hv
  have hh' : 0 < H := mul_pos (by norm_num : (0:ℝ) < 17) hu
  have hj' : 0 < J := hj
  have he : 1 - Y / (D * W) * (1 - P / W) = J / (D * W * W) := by
    unfold J
    field_simp
  have hp : 0 < H * U * W * D * V * J * 17 * W := by positivity
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_left _ hp
  refine le_trans hh (le_of_eq ?_)
  norm_num only [poly,lit_R,Nat.cast_ofNat,Nat.cast_one]
  change (A * t * W * W * D * V + (A * N * W + H * Y * V) * (U - C) +
      M * C * W * D * V - H * U * W * D * V) * J * 17 * W +
    M * C * R * D * (A * D * W * W + H * Y * (W - P)) =
      (bill (A / H) (t / V) (N / (D * V)) (Y / (D * W))
        (M / H) (C / U) (R / W) (P / W) - 1) * (H * U * W * D * V * J * 17 * W)
  rw [bill,he]
  field_simp
  unfold H U
  ring

end SPR.N9.Triangle
end
