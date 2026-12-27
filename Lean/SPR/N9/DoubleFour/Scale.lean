import SPR.N9.DoubleFour.Source
import SPR.N9.DoubleFour.Differences

/-!
# Normalize the two physical derivatives in the same unit
-/

namespace SPR.N9.DoubleFour

noncomputable section


open SPR.N8.Horizontal

namespace Scale

variable (E : Layout)

def span := E.w-E.c
def left (t : ℝ) := (E.c-t)/span E
def right (t : ℝ) := (t-E.c)/span E

theorem pos : 0 < span E := sub_pos.mpr E.cw
theorem left_pos {t : ℝ} (ht : t < E.c) : 0 < left E t := div_pos (sub_pos.mpr ht) (pos E)
theorem right_pos {t : ℝ} (ht : E.c < t) : 0 < right E t := div_pos (sub_pos.mpr ht) (pos E)
theorem left_lt {x y : ℝ} (h : x < y) : left E y < left E x :=
  div_lt_div_of_pos_right (sub_lt_sub_left h _) (pos E)
theorem right_lt {x y : ℝ} (h : x < y) : right E x < right E y :=
  div_lt_div_of_pos_right (sub_lt_sub_right h _) (pos E)

theorem sub (x y : ℝ) : right E x - right E y = (x-y)/span E := by
  unfold right
  rw [← sub_div,sub_sub_sub_cancel_right]

theorem add (x y : ℝ) : right E x + left E y = (x-y)/span E := by
  unfold right left
  rw [← add_div,sub_add_sub_cancel]

theorem before (x : ℝ) : 1-right E x = (E.w-x)/span E := by
  simpa only [right,show E.w-E.c = span E from rfl,div_self (pos E).ne'] using sub E E.w x

theorem later (x : ℝ) : 1+left E x = (E.w-x)/span E := by
  have hh : right E E.w = 1 := div_self (pos E).ne'
  rw [← hh,add]

def atRate (x : ℝ) :=
  body (left E E.a) (left E E.b) (right E E.d) (right E x)

theorem rate (x : ℝ) : atRate E x = span E * actual E x := by
  rw [atRate,body,add,add,sub,before,right,actual]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

def center := left E 0

theorem center_eq : center E = E.c/span E := by simp [center,left]

end Scale

namespace Source
open Scale
variable {E : Layout} (F : Source E)
include F

theorem ep' :
    1/(1+center E) + 1/(1+left E E.α) + 1 + 1/(1-right E E.u) <
      2/(1+left E E.a) + 2/(1+left E E.b) := by
  rw [center,later,later,before,later,later,sub_zero]
  have h := mul_lt_mul_of_pos_left F.ep (pos E)
  unfold SPR.N8.Fourth.EndBound at h
  have hh : span E * (1/(E.w-E.c)) = 1 := mul_one_div_cancel (pos E).ne'
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv] at hh h ⊢
  linarith only [hh,h]

theorem initial' : 0 < atRate E E.u := by
  rw [rate]
  exact mul_pos (pos E) F.start

theorem diff' : atRate E E.v - atRate E E.u <
    (right E E.v-right E E.u)*
      (9/(4*(center E)^2)+2/((1-right E E.u)*(1-right E E.v))) := by
  rw [rate,rate,sub,before,before,center_eq,← mul_sub]
  refine (mul_lt_mul_of_pos_left F.difference (pos E)).trans_eq ?_
  have := pos E
  have := E.cp
  have := sub_pos.mpr E.uw
  have := sub_pos.mpr E.vw
  field_simp

theorem paid' : (right E E.v+left E E.b)*atRate E E.v -
    (right E E.u+left E E.b)*atRate E E.u <
    (right E E.v-right E E.u)*
      (5/center E+2*(1+left E E.b)/((1-right E E.u)*(1-right E E.v))) := by
  rw [rate,rate,add,add,sub,before,before,center_eq,later]
  have hh (x y : ℝ) : x / span E * (span E * y) = x*y := by
    rw [← mul_assoc,div_mul_cancel₀ _ (pos E).ne']
  rw [hh,hh]
  refine F.weighted.trans_eq ?_
  have := pos E
  have := E.cp
  have := sub_pos.mpr E.uw
  have := sub_pos.mpr E.vw
  field_simp

end Source

end
end SPR.N9.DoubleFour

