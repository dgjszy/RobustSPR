import SPR.N8.Projection445.Weight

/-!
# Both prices in the same coordinates and the actual point displacement
-/

namespace SPR.N8.Projection445

noncomputable section

open Scale44 Shared44

namespace Profile

variable (P : Profile)

open Shared44.Shape

def r := P.G.s - 1
def χ := P.r / P.G.z
def lam₀ := P.r / (1 - P.G.i)

theorem rpos : 0 < P.r := sub_pos.mpr P.G.s1
theorem χp : 0 < P.χ := div_pos P.rpos P.G.zp
theorem lamp : 0 < P.lam₀ := div_pos P.rpos (sub_pos.mpr P.G.i1)
theorem lamχ : P.lam₀ < P.χ :=
  div_lt_div_of_pos_left P.rpos P.G.zp (by have h := P.G.ia; linarith only [h])

theorem minima (G : Geometry) : (G.s - G.a) / (G.s - 1) ≤ gain G := by
  rw [gain, div_le_div_iff₀ (sub_pos.mpr G.s1) (sub_pos.mpr G.D1)]
  have hu := (div_lt_iff₀ G.sp).mp G.Dp
  linarith only [mul_pos (sub_pos.mpr G.a1) (sub_pos.mpr hu)]

theorem weight_eq (G : Geometry) :
    G.u * (W G * weight G) =
    (1 - G.i) / G.i * ((G.s - 1) * (1 - G.b) / (G.s - G.b)) *
      gain G ^ 2 * feeA G ^ 2 * feeB G := by
  have ht : G.t * (1 + G.d) = 1 :=
    div_mul_cancel₀ 1 (add_pos zero_lt_one G.dp).ne'
  have hu := G.up
  have hi := G.ip
  have hv := G.Up
  have hs := G.sp
  rw [W, weight,G.lq,ratio]
  calc
    _ = (G.t * (1 + G.d)) * ((1 - G.i) / G.i) *
        (((1 - G.b) * G.s / (G.s - G.b)) * G.p) *
        gain G ^ 2 * feeA G ^ 2 * feeB G := by field_simp
    _ = _ := by
      have he : ((1 - G.b) * G.s / (G.s - G.b)) * G.p =
          (G.s - 1) * (1 - G.b) / (G.s - G.b) := by
        rw [Geometry.p]
        have hh := sub_pos.mpr G.bs
        field_simp
      rw [ht, he, one_mul]

theorem price_a (H : P.Touch) :
    (1 - P.G.i) / P.G.i *
      ((1 - P.G.b) / (P.G.s - P.G.b) * ((1 + P.χ) ^ 2 / P.χ)) *
      (feeA P.G ^ 2 * feeB P.G) * P.g P.G.a <
      P.G.a * P.G.u * P.roof := by
  let G := P.G
  have he := mul_lt_mul_of_pos_left (P.payment H) P.G.up
  rw [← mul_assoc, weight_eq] at he
  have hx := sq_le_sq₀ (div_pos (sub_pos.mpr G.as') (sub_pos.mpr G.s1)).le
    (gain_pos G).le |>.mpr (minima G)
  have hh := mul_le_mul_of_nonneg_left hx
    (mul_pos (div_pos (sub_pos.mpr G.i1) G.ip) (div_pos
      (mul_pos (sub_pos.mpr G.s1) (sub_pos.mpr G.b1)) (sub_pos.mpr G.bs))).le
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sq_nonneg (feeA G))) (feeB_pos G).le) (P.gp G.a)
  have hm := ht.trans_lt he
  have hu : (G.s - 1) * ((G.s - G.a) / (G.s - 1)) ^ 2 =
      G.z * ((1 + P.χ) ^ 2 / P.χ) := by
    change _ = G.z * ((1 + (G.s - 1) / G.z) ^ 2 / ((G.s - 1) / G.z))
    have hr := sub_pos.mpr G.s1
    have hz := G.zp
    unfold Geometry.a
    field_simp
    ring
  apply lt_of_mul_lt_mul_left _ G.zp.le
  rw [div_eq_mul_one_div ((G.s - 1) * (1 - G.b)), mul_assoc (G.s - 1),
      ← mul_assoc, mul_right_comm _ (G.s - 1), mul_assoc _ (G.s - 1), hu] at hm
  rw [div_eq_mul_one_div (1 - P.G.b)]
  linarith only [hm]

/-- The second price with no overshoot factor. -/
theorem price_b :
    ((1 - P.G.i) / (P.G.i * P.G.z)) * P.G.l₀ ^ 2 *
        P.g P.G.b * correction P.G ^ 2 < P.G.H * P.roof := by
  refine lt_of_le_of_lt ?_ P.second
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (P.gp _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← div_div, div_eq_mul_one_div _ P.G.z, Geometry.amp]
  apply mul_le_mul_of_nonneg_left _ (div_pos (sub_pos.mpr P.G.i1) P.G.ip).le
  exact div_le_div_of_nonneg_right (one_le_pow₀ P.G.B1.le) P.G.zp.le

end Profile

end
end SPR.N8.Projection445
