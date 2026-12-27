import SPR.N9.Opposed.Limit
import SPR.N9.Opposed.Fees

/-!
# The value at the other contact and the derivative use the same distances
-/

namespace SPR.N9.Opposed

noncomputable section


open Real

namespace Window

variable (h : Window)


theorem payment :
    (1-h.A)*(1-1/(1+h.L)) ≤
      h.C-h.A + (h.t-h.A) + (h.T-h.l) + (2*h.W-h.J) + (h.b-h.k) := by
  have hs := sub_pos.mpr h.one
  have u := Fee.ratio (le_refl _) (sub_pos.mpr h.Ct) (sub_le_sub_left h.AC.le 1)
  have v := Fee.ratio (le_refl _) (sub_pos.mpr h.tt) (sub_le_sub_left h.At.le 1)
  have w := Fee.ratio (sub_le_sub_left (h.lT.trans h.TA).le 1)
    (sub_pos.mpr (h.TA.trans h.one)) (sub_le_sub_left h.lT.le 1)
  have x := Fee.tail (sub_le_self 1 h.Ap.le) h.Jp h.JW
  have y := Fee.ratio (show 1-h.A ≤ 1+h.b by linarith only [h.Ap,h.bp])
    (add_pos one_pos h.kp) (add_le_add_right h.kb.le _)
  have he := (Fee.times hs (Fee.times hs (Fee.times hs (Fee.times hs u v) w) x) y).bill
  have hp := h.price
  have hb := add_pos one_pos h.bp
  have hn := add_pos one_pos h.np
  have hw := add_pos one_pos h.wp
  have hl := sub_pos.mpr (h.lT.trans (h.TA.trans h.one))
  have hj := add_pos one_pos h.Lp
  have eq : 1/(1+h.L) =
      (1-h.C)/(1-h.A)*((1-h.t)/(1-h.A))*((1-h.T)/(1-h.l))*
        ((1+h.J)/(1+h.W)^2)*((1+h.k)/(1+h.b)) := by
    field_simp
    apply mul_left_cancel₀ (mul_pos (sq_pos_of_pos hn) hb).ne'
    have hh := h.equal
    rw [mul_right_comm _ (1+h.k) (1+h.Z),mul_assoc _ (1+h.K) (1+h.Z),←hp] at hh
    linear_combination hh
  rw [eq]
  linarith only [he]

theorem threshold :
    h.D + h.L/(h.X*(1+h.b)) < (1+h.n)*h.L := by
  let a := h.L / (1+h.b)
  have hx := add_pos one_pos h.bp
  have ha : 0 < a := div_pos h.Lp hx
  have hb : a < h.b := (div_lt_self h.Lp (lt_add_of_pos_right _ h.bp)).trans
    (h.small.trans h.pb)
  have hc : a ≤ 1-1/(1+h.L) := by
    have hh := add_pos one_pos h.Lp
    rw [show 1-1/(1+h.L) = h.L/(1+h.L) by field_simp; ring]
    exact div_le_div_of_nonneg_left h.Lp.le hh
      (add_le_add_right (h.small.trans h.pb).le _)
  have hd : (1+a)*(h.t-h.Y) ≤ h.m+h.J := by
    rcases le_total h.t h.Y with ht|ht
    · exact (mul_nonpos_of_nonneg_of_nonpos (add_pos one_pos ha).le
        (sub_nonpos.mpr ht)).trans (add_nonneg h.m₀ h.Jp.le)
    exact (mul_le_mul_of_nonneg_right ((add_le_add_right hb.le _).trans h.big.le)
      (sub_nonneg.mpr ht)).trans h.bound
  rw [mul_comm h.X,← div_div, show h.L/(1+h.b) = a from rfl,
    div_eq_mul_one_div,←show 1-h.Y = 1/h.X by unfold Y; ring]
  unfold D
  linarith only [h.price,h.slope,hd,h.payment,mul_pos ha (sub_pos.mpr h.At),
    mul_pos h.Rp h.zp,mul_le_mul_of_nonneg_left hc (sub_pos.mpr h.one).le]

end Window

end
end SPR.N9.Opposed

