import Mathlib.Tactic

/-!
# Signs of the mixed polynomial at the four types of contact
-/
namespace SPR.N9.Residues
noncomputable section

namespace Corner
variable {X T F G H I : ℝ}

def mix (X T F G H I : ℝ) :=
  F * I * (X * G + T * H) + G * H * (X * F + T * I)

theorem atP (hx : X < 0) (ht : 0 < T) (he : F < G) (hd : H < I)
    (h : X * G + T * H = 0) (hp : 0 < G * H) : 0 < mix X T F G H I := by
  rw [mix,h,mul_zero,zero_add]
  exact mul_pos hp (by linarith only [h,mul_lt_mul_of_neg_left he hx,mul_lt_mul_of_pos_left hd ht])

theorem atQ (hx : 0 < X) (ht : T < 0) (he : F < G) (hd : H < I)
    (h : X * F + T * I = 0) (hp : 0 < F * I) : 0 < mix X T F G H I := by
  rw [mix,h,mul_zero,add_zero]
  exact mul_pos hp (by linarith only [h,mul_lt_mul_of_pos_left he hx,mul_lt_mul_of_neg_left hd ht])

theorem upper (h : X * G + T * I = 0) :
    mix X T F G H I = X * G * (F * I - G * H) := by
  unfold mix
  linear_combination H * (F + G) * h

theorem lower (h : X * F + T * H = 0) :
    mix X T F G H I = X * F * (G * H - F * I) := by
  unfold mix
  linear_combination I * (F + G) * h

theorem from_left (hx : X < 0) (hg : G < 0) (hp : F * I < 0) (hq : 0 < G * H)
    (h : X * G + T * I = 0) : mix X T F G H I < 0 := by
  rw [upper h]
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hx hg) (sub_neg.mpr (hp.trans hq))

theorem from_right (hx : X < 0) (hg : 0 < G) (hp : 0 < F * I) (hq : G * H < 0)
    (h : X * G + T * I = 0) : mix X T F G H I < 0 := by
  rw [upper h]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hx hg) (sub_pos.mpr (hq.trans hp))

theorem inside_left (hx : 0 < X) (hf : 0 < F) (hp : 0 < F * I) (hq : G * H < 0)
    (h : X * F + T * H = 0) : mix X T F G H I < 0 := by
  rw [lower h]
  exact mul_neg_of_pos_of_neg (mul_pos hx hf) (sub_neg.mpr (hq.trans hp))

theorem inside_right (hx : 0 < X) (hf : F < 0) (hp : F * I < 0) (hq : 0 < G * H)
    (h : X * F + T * H = 0) : mix X T F G H I < 0 := by
  rw [lower h]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx hf) (sub_pos.mpr (hp.trans hq))
end Corner

end
end SPR.N9.Residues
