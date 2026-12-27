import SPR.N9.PeakPrice.Joint
import SPR.N9.FifthGain.PeakLine

/-!
# The exact correction for the difference between two shifts

The arbitrary early location and the joint slope need not coincide.
Retaining both produces a positive correction to the high estimate.
-/

noncomputable section
namespace SPR.N9.PeakPrice
open Secant Pencil Split Chord9

variable {x y h m L I b : ℝ}

theorem below (hy : 0 < y) (ha : L < h) (hb : I < h) (hd : h*y < 1) :
    rate y (pair L I h y) < L ∧ rate y (pair L I h y) < I := by
  have hl := (mul_lt_mul_of_pos_right ha hy).trans hd
  have hi := (mul_lt_mul_of_pos_right hb hy).trans hd
  constructor
  · rw [rate,div_lt_iff₀ hy,sub_lt_comm,pair,lt_div_iff₀ (sub_pos.mpr hd)]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_right hb hy) _)
      (sub_pos.mpr hl)
  exact rate_small hy ha hd hi

theorem corrected (hx : b*x < 1) (hm : m*x < 1) (hh : h*x < 1)
    (ht : (h-m) * pair L I h x < (L-m)*(1-I*x) + (I-m)*(1-L*x)) :
    (h-b) * pair L I h x + (m-b) * (1-L*x)*(1-I*x)/(1-m*x) <
      (L-b)*(1-I*x) + (I-b)*(1-L*x) := by
  have he : pair L I h x * (1-h*x) = (1-L*x)*(1-I*x) :=
    div_mul_cancel₀ _ (sub_pos.mpr hh).ne'
  rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (sub_pos.mpr hm)]
  have hd := congrArg (fun z : ℝ => (m-b)*z) he
  dsimp only at hd
  linarith only [hd,mul_lt_mul_of_pos_right ht (sub_pos.mpr hx)]

variable {M : Face} (p : Peak M)

theorem joint_below : joint p < left M ∧ joint p < right M := by
  have hl : left M < top M := div_lt_div_of_pos_right
    (M.wm 4 5 (by decide) (by decide) (by decide)) (ip M)
  have hr : right M < top M := div_lt_div_of_pos_right (hw M) (ip M)
  have hh := below (show 0 < Secant.y M from pp M _) hl hr (domain M _)
  exact ⟨(squeeze p).trans hh.1,(squeeze p).trans hh.2⟩

theorem joint_estimate (hb : b * p.x < 1) :
    (top M - b) * highPair M p.x +
      (joint p-b)*(1-left M*p.x)*(1-right M*p.x)/(1-joint p*p.x) <
      (left M-b)*(1-right M*p.x)+(right M-b)*(1-left M*p.x) := by
  have hg := joint_good p
  have hm := sub_pos.mp (hg.before p.gap)
  exact corrected hb hm (domain M _) (high p.gap hm hg.end_lt (domain M _) (domain M _)
    (joint_below p).1 (joint_below p).2 (joint_drop p))

end SPR.N9.PeakPrice
end
