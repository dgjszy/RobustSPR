import SPR.N9.Across45.Chord

/-!
# Distances and price factors normalized at the second contact
-/

namespace SPR.N9.Across45

noncomputable section

open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)

def len := L.v - L.u
def left (x : ℝ) := L.len/(L.v-x)
def right (x : ℝ) := L.len/(x-L.v)

theorem dl : 0 < L.len := sub_pos.mpr L.uv

variable {a b : ℝ}

theorem lpos (h : a < L.u) : 0 < L.left a :=
  div_pos L.dl (sub_pos.mpr (h.trans L.uv))

theorem lone (h : a < L.u) : L.left a < 1 :=
  (div_lt_one (sub_pos.mpr (h.trans L.uv))).mpr (sub_lt_sub_left h _)

theorem lmono (ha : a < b) (hb : b < L.u) : L.left a < L.left b :=
  div_lt_div_of_pos_left L.dl (sub_pos.mpr (hb.trans L.uv)) (sub_lt_sub_left ha _)

theorem rplus (h : L.v < a) : 0 < L.right a := div_pos L.dl (sub_pos.mpr h)

theorem rmono (ha : L.v < a) (hb : a < b) : L.right b < L.right a :=
  div_lt_div_of_pos_left L.dl (sub_pos.mpr ha) (sub_lt_sub_right hb _)

theorem lfac (h : a < L.u) : (L.v-a)*L.left a = L.len :=
  mul_div_cancel₀ _ (sub_pos.mpr (h.trans L.uv)).ne'

theorem rfac (h : L.v < a) : (L.v-a)*(-L.right a) = L.len := by
  rw [←neg_sub a L.v,neg_mul_neg]
  exact mul_div_cancel₀ _ (sub_pos.mpr h).ne'

theorem lread (h : a < L.u) : L.u-a = (L.v-a)*(1-L.left a) := by
  rw [mul_sub,mul_one,L.lfac h,len]
  ring

theorem rread (h : L.v < a) : L.u-a = (L.v-a)*(1+L.right a) := by
  have he := L.rfac h
  rw [mul_neg,len] at he
  rw [mul_add,mul_one]
  linarith only [he]

theorem rstep (h : L.v < a) : L.gain a = - Real.log (1+L.right a) := by
  unfold gain step changeLog
  rw [L.rread h,Real.log_mul (sub_ne_zero.mpr h.ne) (by have := L.rplus h; positivity)]
  ring

theorem late_gap :
    (1+L.right L.d)*(1+L.right L.z) < (1+L.right L.k)*(1+L.right L.p) := by
  have h := L.budget (show growth L.u L.v L.E < growth L.u L.v L.F₁ + 0 by
    rw [add_zero]; exact L.first_bound)
  rw [L.rstep L.vd,L.rstep L.vz,L.rstep L.vk,L.rstep L.vp] at h
  have hd := L.rplus L.vd
  have hz := L.rplus L.vz
  have hx := L.rplus L.vk
  have hp := L.rplus L.vp
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  linarith only [h]

end Layout

end
end SPR.N9.Across45
