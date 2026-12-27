import SPR.N9.TwoPrices.Scalar

/-!
# Read the charge on the whole interval using positivity of the width
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

variable {A : Vertical.Layout} {E : ℝ[X]}

def fee (A : Vertical.Layout) (t : ℝ) :=
  charge (1/t) (right A.w t) (right A.y t)

theorem left_pos {z t : ℝ} (h : z < t) : 0 < left z t :=
  one_div_pos.mpr (sub_pos.mpr h)

theorem right_pos {z t : ℝ} (h : t < z) : 0 < right z t :=
  one_div_pos.mpr (sub_pos.mpr h)

theorem lt_left {z w t : ℝ} (h : z < w) (ht : w < t) : left z t < left w t :=
  one_div_lt_one_div_of_lt (sub_pos.mpr ht) (sub_lt_sub_left h _)

def make (B : Width E) {t : ℝ} (hc : A.c < t) (hd : t < A.d)
    (h : balance A E t) (hp : 2 * fee A t ≤ left A.b t) : Bill := by
  have ht := A.cp.trans hc
  have ha := A.ac.trans hc
  have hw := hd.trans A.dw
  have hy := hw.trans A.wy
  refine ⟨left A.a t,left A.b t,left A.c t,1/t,right A.w t,right A.y t,
    one_div_pos.mpr ht,right_pos hw,right_pos hy,?_,lt_left A.ab (A.bc.trans hc),hp,?_⟩
  · exact one_div_lt_one_div_of_lt (sub_pos.mpr ha) (sub_lt_self t A.ap)
  have h₁ := lt_left (A.ri.trans A.ia) ha
  have h₂ : right A.w t < right A.d t :=
    one_div_lt_one_div_of_lt (sub_pos.mpr hd) (sub_lt_sub_right A.dw _)
  have h₃ := right_pos (hy.trans A.yj)
  have h₄ := Interval.cap B ht
  rw [show (4:ℝ)/t = 4*(1/t) by ring] at h₄
  unfold balance at h
  linarith only [h,h₁,h₂,h₃,h₄]

theorem pay_both (hp : 2 * fee A A.v ≤ left A.b A.v) :
    2 * fee A A.u ≤ left A.b A.u := by
  have h₁ : (A.u-A.b)*(1/A.u) ≤ (A.v-A.b)*(1/A.v) := by
    have hu := A.up
    have hv := A.vp
    field_simp
    linarith only [mul_pos A.bp (sub_pos.mpr A.uv)]
  have h₂ (z : ℝ) (hz : A.v < z) :
      (A.u-A.b)*right z A.u ≤ (A.v-A.b)*right z A.v :=
    mul_le_mul (sub_le_sub_right A.uv.le _) (one_div_le_one_div_of_le
      (sub_pos.mpr hz) (sub_le_sub_left A.uv.le z))
      (right_pos (A.uv.trans hz)).le (sub_pos.mpr (A.bu.trans A.uv)).le
  rw [left,le_div_iff₀ (sub_pos.mpr (A.bu.trans A.uv))] at hp
  rw [left,le_div_iff₀ (sub_pos.mpr A.bu)]
  unfold fee charge at *
  linarith only [hp,h₁,h₂ _ A.vw,h₂ _ (A.vw.trans A.wy)]

end
end SPR.N9.TwoPrices
