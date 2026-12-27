import SPR.N9.TwoPrices.Tilt

/-!
# A common bound for the remote pole and the last upper root
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

open Relocate
namespace Band
variable (C : Layout)

def limitQ (t : ℝ) := fall C C.δ t + (t-C.v)*budget C/2

theorem amount : 2*eQ C < budget C := by
  have h := paid C
  unfold debit at h
  linarith only [h,pos_a C,pos_r C,pos_b C,pos_l C,pos_h C,pos_p C]

theorem remote {t : ℝ} (ht : C.v < t) (hd : t < C.δ) :
    (fall C C.q t)^2 < fall C C.l t * limitQ C t := by
  have hq := hd.trans C.δq
  have hp := sub_pos.mpr ht
  have h₁ : fall C C.q t < fall C C.l t :=
    sub_lt_sub_left (mul_lt_mul_of_pos_left (show right C.l C.v < right C.q C.v from
      one_div_lt_one_div_of_lt (sub_pos.mpr (vq C)) (sub_lt_sub_right C.ql _)) hp) _
  have h₂ : fall C C.q t < limitQ C t := by
    have he := mul_lt_mul_of_pos_left (amount C) hp
    unfold eQ Q Q₀ at he
    unfold limitQ fall
    linarith only [he]
  rw [sq]
  exact mul_lt_mul_of_pos_left h₂ (falling C hq ht) |>.trans
    (mul_lt_mul_of_pos_right h₁ ((falling C hq ht).trans h₂))

theorem limit_pos {t : ℝ} (ht : C.v < t) (hd : t < C.δ) : 0 < limitQ C t :=
  add_pos (falling C hd ht)
    (div_pos (mul_pos (sub_pos.mpr ht) (budget_pos C)) two_pos)

theorem last_pair :
    (fall C C.p C.N)^2 * (fall C C.q C.N)^2 <
      fall C C.l C.N * ((fall C C.y C.N)^2 * limitQ C C.N) := by
  have h := sub_pos.mpr (vN C)
  have h₁ : fall C C.y C.N < fall C C.p C.N :=
    sub_lt_sub_left (mul_lt_mul_of_pos_left (pP C) h) _
  have h₂ : fall C C.p C.N < 0 := by
    apply neg_of_mul_pos_left _ (sub_neg.mpr (vp C)).le
    rw [fall_eq C (vp C)]
    exact sub_pos.mpr C.pN
  have h₃ : (fall C C.p C.N)^2 < (fall C C.y C.N)^2 := by
    linarith only [mul_pos_of_neg_of_neg (sub_neg.mpr h₁) (add_neg (h₁.trans h₂) h₂)]
  rw [mul_left_comm (fall C C.l C.N)]
  exact (mul_lt_mul_of_pos_right h₃
    (sq_pos_of_pos (falling C (C.Nδ.trans C.δq) (vN C)))).trans
      (mul_lt_mul_of_pos_left (remote C (vN C) C.Nδ) (sq_pos_of_ne_zero (h₁.trans h₂).ne))

end Band

end
end SPR.N9.TwoPrices
