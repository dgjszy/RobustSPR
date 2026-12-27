import SPR.N9.Quartet.Payment

/-!
# Two nonnegative lower bounds for a single net rate
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)


open Plot

theorem net_bounds {j : ℝ} (hj : 0 ≤ j) (hf : funded I j)
    (ha : Allowed L.m L.p L.l L.K) :
    0 ≤ net I j ∧ L.K / L.p ≤ net I j := by
  have ht := mul_nonneg I.cost_pos.le hj
  have hp := L.pp
  have h₀ : L.K / L.p = 2 / L.p - L.degreeMean / L.p := by unfold Frame.K; ring
  have h₁ : 2 / L.p ≤ 1 + 1 / L.p := by
    field_simp
    linarith only [L.step,L.mpos]
  unfold net
  rcases hf with hf|hf
  · have he := ha.positive hp L.step L.pl L.balance.1
    have hh : L.degreeMean / L.p < 1 + 1 / L.p := by
      unfold Frame.K at he
      field_simp
      linarith only [he,L.step]
    constructor <;> linarith only [hf,ht,hh,h₀,h₁]
  have hh := div_le_div_of_nonneg_right L.range.2 hp.le
  have he := div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) hp.le
  constructor <;> linarith only [hf.2,ht,hh,h₀,he]

theorem cp (ha : Allowed L.m L.p L.l L.K) : 0 < L.c₀ := by
  have hh := ha.positive L.pp L.step L.pl L.balance.1
  have hm := L.mpos
  unfold Frame.c₀
  field_simp
  linarith only [hh]

include F in
theorem out_net {j b : ℝ} (hj : j ≤ K.amount) (hb : HasDerivAt I.gamma b L.p) :
    I.gamma L.p * net I j + b <
      I.gamma L.p * (1 + K.amount) * (L.rate L.p - L.degreeMean / L.p) := by
  have hh := (F.out_contact hb).2
  have ht : L.degreeMean / L.p + I.cost < fee I := by
    unfold fee
    linarith only [I.tail,I.upper_rate]
  have h : net I j + (1 + K.amount) * (L.degreeMean / L.p) <
      I.slope L.p + 2 * (I.e - I.q) + K.amount * fee I := by
    unfold net
    linarith only [I.tail,mul_lt_mul_of_pos_left ht K.amount_pos,
      mul_le_mul_of_nonneg_left hj I.cost_pos.le]
  linarith only [hh,mul_lt_mul_of_pos_left h I.front_move.up.1]

end Shape

end
end SPR.N9.Quartet

