import SPR.N9.Middle.Scale

/-!
# The common endpoint by one reciprocal cubic
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Middle
variable (P : Data)

private theorem cubic_end {a v b L H : ℝ} (ha : 0 < a) (hl : a ≤ v)
    (hu : v ≤ b) (hh : 0 ≤ H) :
    L * a - H * a ^ 3 ≤ L * v - H * v ^ 3 ∨
      L * b - H * b ^ 3 ≤ L * v - H * v ^ 3 := by
  rcases hl.eq_or_lt with h|h
  · exact Or.inl (by rw [h])
  have hv := ha.trans h
  have hb := hv.trans_le hu
  by_contra! he
  have hi := mul_pos (sub_pos.mpr he.2) (sub_pos.mpr h)
  have hj := mul_nonneg (sub_nonneg.mpr he.1.le) (sub_nonneg.mpr hu)
  have hk := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hh (sub_nonneg.mpr hl))
    (sub_nonneg.mpr hu)) (sub_nonneg.mpr (hl.trans hu))) (add_pos (add_pos ha hv) hb).le
  linarith only [hi,hj,hk]

def recipFee (R : ℝ) := P.mD R / (R + P.q)

theorem recip_cubic {R : ℝ} (hr : 0 < R) :
    P.recipFee R = (P.p + P.q + P.b) * (1 / (R + P.q)) -
      (1 - P.x) * P.q ^ 2 * (P.q + P.b) * (1 / (R + P.q)) ^ 3 := by
  rw [recipFee,mD,P.mG_alt hr]
  ring

theorem recip_order {R : ℝ} (hr : 0 < R) (h : P.recipFee R ≤ P.recipFee 1) :
    P.mZ R ≤ P.quietZ P.Y := by
  rw [recipFee,recipFee,div_le_div_iff₀ (add_pos hr P.qp) (add_pos one_pos P.qp)] at h
  rw [← P.mZ_one,mZ,mZ,sub_le_sub_iff_left,div_le_div_iff₀ (P.mDp one_pos) (P.mDp hr)]
  have he := mul_le_mul_of_nonneg_left h (mul_pos (mul_pos P.pp (add_pos P.pp P.bp))
    (div_pos (add_pos P.qp (mul_pos (mul_pos P.bp P.hp) P.Yp)) P.qdp)).le
  unfold mT
  unfold qd at he
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

theorem mEndpoint {T : ℝ} (ht : 1 ≤ T) :
    P.mZ T ≤ P.quietZ P.Y ∨ P.mZ P.h ≤ P.quietZ P.Y := by
  have hh := add_pos P.hp P.qp
  have hr := one_pos.trans_le ht
  have he : P.recipFee T ≤ P.recipFee 1 ∨ P.recipFee P.h ≤ P.recipFee 1 := by
    rw [P.recip_cubic hr,P.recip_cubic one_pos,P.recip_cubic P.hp]
    exact cubic_end (one_div_pos.mpr (add_pos hr P.qp))
      (one_div_le_one_div_of_le (add_pos one_pos P.qp) (add_le_add_left ht _))
      (one_div_le_one_div_of_le hh (add_le_add_left P.h1.le _))
      (mul_pos (mul_pos (sub_pos.mpr P.x1) (pow_pos P.qp 2)) (add_pos P.qp P.bp)).le
  exact he.imp (P.recip_order hr) (P.recip_order P.hp)

end
end SPR.N9.Plane.Data
