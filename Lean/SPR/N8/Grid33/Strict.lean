import SPR.N8.Grid33.Basic

/-!
# Strict corner products at zeros of either axis
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five


variable {K : Box 8} (u : Shift.Run K)

theorem strictOdd {e v : Bool} {t : ℝ} (hp : 0 < t) (hz : (u.E e).eval t = 0) :
    0 < u.Q.eval t * (u.H v).eval t := by
  have hh : 0 < (u.S e v).eval t := by
    exact (u.S_nonneg e v hp.le).lt_of_ne (fun h =>
      u.contact_H_ne hp h.symm (by
        have he := h.symm
        rw [u.S_eval, hz, mul_zero, zero_add] at he
        exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hp.ne'
          (u.contact_Q_ne hp h.symm))))
  rw [u.S_eval, hz, mul_zero, zero_add, mul_assoc] at hh
  exact pos_of_mul_pos_right hh hp.le

theorem strictEven {e v : Bool} {t : ℝ} (hp : 0 < t) (hz : (u.H v).eval t = 0) :
    0 < u.P.eval t * (u.E e).eval t := by
  have hh := (u.S_nonneg e v hp.le).lt_of_ne (fun h => u.contact_H_ne hp h.symm hz)
  rwa [u.S_eval, hz, mul_zero, add_zero] at hh

theorem strictQ {e : Bool} {t : ℝ} (hp : 0 < t) (hz : u.Q.eval t = 0) :
    0 < u.P.eval t * (u.E e).eval t := by
  have hh := (u.S_nonneg e false hp.le).lt_of_ne (fun h => u.contact_Q_ne hp h.symm hz)
  rwa [u.S_eval, hz, mul_zero, zero_mul, add_zero] at hh

theorem leftNeg {a b : ℝ} (h : 0 < a * b) (hb : b < 0) : a < 0 := by
  by_contra! ha
  exact (mul_nonpos_of_nonneg_of_nonpos ha hb.le).not_gt h

end
end SPR.N8.Grid33
