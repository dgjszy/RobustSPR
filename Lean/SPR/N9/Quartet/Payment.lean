import SPR.N9.Quartet.RawValue
import SPR.N9.Quartet.Derivative

/-!
# The true slope ceiling supplied by the second contact
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)


open SPR.N8.Tail56 (mean)
open Plot

def funded (I : Plot L) (j : ℝ) : Prop :=
  1 + 1 / L.p ≤ 2 * I.e + I.cost - 2 * I.q + I.cost * j / 2 ∨
  2 < L.m ∧ 4 / L.p ≤ 2 * I.e + I.cost - 2 * I.q + I.cost * j / 2

def net (I : Plot L) (j : ℝ) :=
  2 * (I.e - I.q) - L.degreeMean / L.p + I.cost * (1 + j)

theorem roof (L : Frame) [L.Active] : L.rate L.p < 1 + 1 / L.p := by
  have h : 1 < L.p - L.h := by linarith only [L.hm,L.step]
  have hh := (one_div_lt_one_div_of_lt zero_lt_one h).trans_eq (div_one (1:ℝ))
  have he := (Laurent.range L.even L.pp).2
  unfold Frame.rate Frame.height
  exact add_lt_add_of_lt_of_le hh
    (div_le_div_of_nonneg_right (by linarith only [he]) L.pp.le)

include F

theorem cap {j : ℝ} (hj : j ≤ K.amount) (hf : funded I j) :
    Allowed L.m L.p L.l L.K := by
  rcases hf with hf|hf
  · left
    rw [show 2 - L.K = L.degreeMean by unfold Frame.K; ring]
    by_contra! h
    obtain ⟨_,_,a,b,_,hb,ha,_,hb'⟩ := I.front_move
    have hh := (F.out_contact hb).2
    have hp := I.front_move.up.1
    have ht := mul_lt_mul_of_pos_left (roof L) (mul_pos hp (add_pos zero_lt_one K.amount_pos))
    have hm : 1 + 1 / L.p + I.cost / 2 < fee I := by
      unfold fee
      linarith only [h,I.tail]
    have hy : (1 + K.amount) * (1 + 1 / L.p) <
        I.slope L.p + 2 * (I.e - I.q) + K.amount * fee I := by
      linarith only [mul_lt_mul_of_pos_left hm K.amount_pos,I.tail,hf,
        mul_le_mul_of_nonneg_left hj I.cost_pos.le]
    linarith only [hh,ht,mul_lt_mul_of_pos_left hy hp,
      (mul_nonneg (sq_nonneg (chi L)) ha).trans hb']
  exact Or.inr hf.1

end Shape

end
end SPR.N9.Quartet

