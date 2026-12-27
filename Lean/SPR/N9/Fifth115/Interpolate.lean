import SPR.N9.Origin115.Chain

/-!
# Eliminate the unknown weak root using the original three values
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

/-- True first value, and affine extrapolation to the two rows bracketing d. -/
def oddEntry (t : ℝ) := (t-D.c)*t*(t-D.η)
def trend (t : ℝ) := (t-D.h)*(t-D.l)*(t-D.k)*(t-D.n)
def orderCost (t : ℝ) := (t-D.r)*(t-D.s)*(t-D.α)/D.oddEntry t

def scaleRoot (t : ℝ) := (D.h-t)*(D.l-t)*(D.k-t)*(D.n-t) /
  ((D.j-t)*(D.β-t)*(D.ν-t))

theorem interpolate {t : ℝ} (hz : D.S t = 0) (ht : D.oddEntry t ≠ 0)
    (hj : t < D.j) (hb : t < D.β) (hn : t < D.ν) :
    D.g*(t-D.d) = D.orderCost t*(t-D.i)*D.scaleRoot t := by
  have he : D.weak t * D.low t = D.oddEntry t * D.orderCost t * (t-D.i) * D.trend t := by
    rw [orderCost,mul_div_cancel₀ _ ht]
    unfold weak low trend
    ring
  have hh : D.odd t = -D.oddEntry t*(t-D.d)*((D.j-t)*(D.β-t)*(D.ν-t)) := by
    unfold odd oddEntry
    ring
  rw [S,he,hh] at hz
  have hv := mul_pos (mul_pos (sub_pos.mpr hj) (sub_pos.mpr hb)) (sub_pos.mpr hn)
  rw [scaleRoot,← mul_div_assoc,eq_div_iff hv.ne']
  apply mul_left_cancel₀ ht
  rw [show (D.h-t)*(D.l-t)*(D.k-t)*(D.n-t) = D.trend t by unfold trend; ring]
  linear_combination -hz

theorem startCost : D.orderCost D.τ*(D.i-D.τ) = D.initial := by
  unfold orderCost oddEntry initial mass
  rw [← neg_sub D.r,← neg_sub D.s,← neg_sub D.c,← neg_sub D.η]
  simp only [neg_mul,mul_neg,neg_neg]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem sx' : D.s < D.x := D.sd.trans D.dx
theorem xj' : D.x < D.j := D.xβ.trans (D.βh.trans (D.hm.trans D.mj))
theorem xν' : D.x < D.ν := D.xβ.trans (D.βh.trans D.hν)

namespace Live
variable {D} (h : D.Live)
include h

theorem start_eq : D.g*(D.d-D.τ) = D.initial*D.scaleRoot D.τ := by
  have hp : 0 < D.oddEntry D.τ := mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (sub_neg.mpr D.τc) (D.αp.trans D.ατ)) (sub_neg.mpr D.τη)
  have he := D.interpolate h.first hp.ne' D.τj D.τβ D.τν
  rw [← neg_sub D.i,mul_neg,D.startCost] at he
  linarith only [he]

theorem x_eq : D.g*(D.x-D.d) = D.orderCost D.x*(D.x-D.i)*D.scaleRoot D.x := by
  have hp : 0 < D.oddEntry D.x := mul_pos (mul_pos (sub_pos.mpr (D.cs.trans D.sx'))
    (D.αp.trans (D.ατ.trans D.τx))) (sub_pos.mpr (D.ηb.trans D.bx))
  exact D.interpolate h.middle hp.ne' D.xj' D.xβ D.xν'

end Live

end
end SPR.N9.Twelve.Frame
