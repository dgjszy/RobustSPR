import SPR.N8.Reverse567.First

/-!
# Two simultaneous inequalities after eliminating the remote root Y
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

/-- Dimensionless allocation used in the first two rows. -/
def μ (B : Frame) := B.α * (B.s-B.z) / (B.z * (B.s-B.α))

theorem mu0 (B : Frame) : 0 < B.μ :=
  div_pos (mul_pos B.αp (sub_pos.mpr B.zs)) (mul_pos B.zp (sub_pos.mpr B.αs))

theorem mu1 (B : Frame) : B.μ < 1 := by
  rw [μ,div_lt_one (mul_pos B.zp (sub_pos.mpr B.αs))]
  linarith only [mul_pos (sub_pos.mpr B.αz) B.sp]

theorem splitPrice (B : Frame) :
    (1 - B.μ) * (1 - B.α / B.s) = 1 - B.α / B.z := by
  have hs := B.sp
  have hz := B.zp
  have ha := sub_pos.mpr B.αs
  unfold μ
  field_simp
  ring

theorem secondPrice (B : Frame) :
    B.μ * (1 - B.α / B.s) * B.z * B.s = B.α * (B.s - B.z) := by
  have hs := B.sp
  have hz := B.zp
  have ha := sub_pos.mpr B.αs
  unfold μ
  field_simp

theorem priced (B : Frame) : 0 < 1 - B.α / B.s :=
  sub_pos.mpr ((div_lt_one B.sp).mpr B.αs)

theorem small (B : Frame) : 0 < B.i - B.s + (B.ξ - B.η) :=
  add_pos (sub_pos.mpr B.si) (sub_pos.mpr B.ηξ)

include H

theorem Data.remote (hh : B.price B.s < B.G) {t c : ℝ} (ht : 0 < t)
    (he : t < B.η) (hc : B.cost t < c) :
    (B.i - B.s + (B.ξ - B.η)) * (1 - B.α / B.s) < c * (B.i - t) := by
  have ha : 0 < B.s-t-(B.ξ-B.η) := by linarith only [he,B.ξs]
  have hb : 0 < B.Y-t-(B.ξ-B.η) := by linarith only [ha,B.sY]
  have hf := (H.pay hh ht he).trans (mul_lt_mul_of_pos_right hc hb)
  have hd : 0 < c := pos_of_mul_pos_left
    ((mul_pos (sub_pos.mpr B.sY) B.priced).trans hf) hb.le
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr B.sY).le
  have hr := mul_pos hd (mul_pos (sub_pos.mpr H.budget) ha)
  linarith only [hr,mul_lt_mul_of_pos_left hf B.small]

theorem Data.zBound (hh : B.price B.s < B.G) :
    (B.c - B.z) * (B.η - B.z) * (B.i - B.s + (B.ξ - B.η)) <
      (B.r - B.z) * (B.s - B.z) * (1 - B.μ) * (B.i - B.z) := by
  have he := H.remote hh B.zp B.zη H.costZ
  rw [div_mul_eq_mul_div,lt_div_iff₀ (mul_pos (sub_pos.mpr B.zc) (sub_pos.mpr B.zη)),
    ← B.splitPrice] at he
  apply lt_of_mul_lt_mul_right _ B.priced.le
  linarith only [he]

theorem Data.aBound (hh : B.price B.s < B.G) :
    4 * (B.a - B.z) * (B.c - B.a) * (B.η - B.a) * (B.i - B.s + (B.ξ - B.η)) <
      (B.s - B.z) * B.μ * (B.a - B.r) * (B.i - B.a) * (B.ρ - B.a) := by
  have he := H.remote hh B.ap B.aη H.costA
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by
    exact mul_pos (mul_pos (pow_pos B.ap 2) (sub_pos.mpr B.ac)) (sub_pos.mpr B.aη))] at he
  have hm : 4*(B.a-B.z)*(B.s-B.a)*B.z*B.s ≤ (B.s-B.z)^2*B.a^2 := by
    linarith only [sq_nonneg ((B.s-B.z-2*(B.a-B.z))*B.z-(B.s-B.z)*(B.a-B.z))]
  have hd := mul_pos (sub_pos.mpr B.za) B.priced
  have ht := mul_lt_mul_of_pos_left he
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (sub_pos.mpr B.za))
      (mul_pos B.zp B.sp))
  have hv := mul_le_mul_of_nonneg_right hm
    (mul_pos (mul_pos (sub_pos.mpr B.ra) B.αp) (mul_pos (sub_pos.mpr B.aρ)
      (sub_pos.mpr B.ai))).le
  have hf := congrArg (fun t => t*(B.s-B.z)*B.a^2*(B.a-B.r)*(B.i-B.a)*(B.ρ-B.a))
    B.secondPrice
  dsimp only at hf
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos B.priced (pow_pos B.ap 2))
    (mul_pos B.zp B.sp)).le
  linarith only [ht,hv,hf]

end Frame

end
end SPR.N8.Reverse567
