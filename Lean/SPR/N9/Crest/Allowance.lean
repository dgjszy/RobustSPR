import SPR.N9.Crest.Base
import SPR.N9.Crest.Small

/-!
# A single reciprocal majorant for both contacts
-/
namespace SPR.N9.Crest
noncomputable section

namespace Source
variable (P : Source)

def M (x : ℝ) := (1 + x) * (x + P.k * P.a) / (x + P.h)^2

def cap (up : Bool) := if up then 1 / 4 else P.b / (1 + P.b)
def L (up : Bool) := P.b + P.cap up * P.q / (P.q + 1 / 2)

theorem cap_pos (up : Bool) : 0 < P.cap up := by
  unfold cap
  split
  · norm_num
  exact div_pos P.bp (add_pos one_pos P.bp)

theorem bL (up : Bool) : P.b < P.L up :=
  lt_add_of_pos_right _ (div_pos (mul_pos (P.cap_pos up) P.qp)
    (add_pos P.qp (by norm_num)))

theorem Lp (up : Bool) : 0 < P.L up := P.bp.trans (P.bL up)

theorem cap_bound (up : Bool) : 1 - 2 * P.h + P.k * P.a < P.cap up := by
  cases up
  · have hx := mul_pos (mul_pos (sub_pos.mpr P.high) (sub_pos.mpr P.b1)) P.ap
    have ha : P.a * (1 + P.b) < 2 * P.b * P.h := by linarith only [P.weak_cap,hx]
    rw [cap,if_neg (by decide),lt_div_iff₀ (add_pos one_pos P.bp)]
    linarith only [ha,P.high,mul_pos (mul_pos (sub_pos.mpr P.k1) P.ap) (add_pos one_pos P.bp)]
  rw [cap,if_pos rfl]
  linarith only [P.square,mul_pos (sub_pos.mpr P.high) (sub_pos.mpr P.h1),P.high]

theorem at_rate (up : Bool) {x : ℝ} (hx : 0 < x) (hq : x < P.q) :
    (x + P.b) * P.M x < x + P.L up := by
  have h : (x + P.h) * (P.M x - 1) < P.cap up * x / (x + P.h) := by
    have hp := add_pos hx P.hp
    unfold M
    field_simp
    linarith only [mul_lt_mul_of_pos_right (P.cap_bound up) hx,P.square]
  have hh : P.cap up * x / (x + P.h) < P.cap up * P.q / (P.q + 1 / 2) := by
    rw [div_lt_div_iff₀ (add_pos hx P.hp) (add_pos P.qp (by norm_num))]
    linarith only [mul_pos (P.cap_pos up) (mul_pos P.qp (sub_pos.mpr P.high)),
      mul_pos (P.cap_pos up) (sub_pos.mpr hq)]
  apply lt_of_mul_lt_mul_right _ (add_pos hx P.hp).le
  have ht := mul_lt_mul_of_pos_left (h.trans hh) (add_pos hx P.bp)
  have he := mul_pos (sub_pos.mpr P.bh) (sub_pos.mpr (P.bL up))
  unfold L at he ⊢
  linarith only [ht,he]

end Source
end
end SPR.N9.Crest
