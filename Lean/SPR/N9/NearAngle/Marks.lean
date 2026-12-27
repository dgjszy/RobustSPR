import SPR.N9.NearAngle.Seventh
import SPR.N8.Bracket33.Dividend

/-!
# Opposite strict signs at p and q for the raised second pole
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open SPR.N8.Tail33
variable {V : View} {s : ℝ}

/-- Positive - slope branch. The endpoint equation also covers χ(q)=1. -/
structure Raised (V : View) (s : ℝ) : Prop extends V.Secant s where
  pos_s : 0 < s
  exact_q : V.l - s * V.q = (V.l - V.q) * V.χ V.q

namespace Raised
variable (H : V.Raised s)
include H

theorem exact_last : V.adjust s V.q * V.χ V.q = 1 := by
  rw [adjust,div_mul_eq_mul_div,← H.exact_q,div_self (H.toSecant.pos V.qp V.ql).ne']

theorem before : V.target s V.p < V.γ - V.p := by
  have ha := V.Aγ.trans V.γp'
  have hv := V.angle_falls ha V.pq
  have hd := (lt_of_lt_of_le hv (le_mul_of_one_le_left
    (one_pos.trans (V.angle_large ha)).le H.toSecant.pay_p))
  have he := mul_lt_mul_of_pos_right hd (sub_pos.mpr V.γp')
  have hi := mul_lt_mul_of_pos_right he (sub_pos.mpr V.pδ)
  have hk := mul_lt_mul_of_pos_left (sub_lt_sub_right V.Nδ V.p)
    (mul_pos V.aq_pos (sub_pos.mpr V.γp'))
  rw [target,div_lt_iff₀ V.aq_pos]
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr V.pN.le)
  unfold reduced
  have hh := congrArg (V.adjust s V.p*·) V.row_p
  dsimp only at hh
  linarith only [hi,hk,hh]

theorem after : V.γ - V.q < V.target s V.q := by
  have h₁ := V.γp'.trans V.pq
  have he : V.target s V.q * (V.N - V.q) = (V.γ - V.q) * (V.δ - V.q) := by
    rw [target,div_mul_eq_mul_div,div_eq_iff V.aq_pos.ne',reduced,mul_assoc,V.row_q]
    linear_combination V.angle V.q * (V.γ - V.q) * (V.δ - V.q) * H.exact_last
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr V.Nq.le)
  linarith only [he,mul_pos (sub_pos.mpr h₁) (sub_pos.mpr V.Nδ)]

theorem new_pole : V.q < V.l / s :=
  (lt_div_iff₀ H.pos_s).mpr (by rw [mul_comm]; exact sub_pos.mp (H.toSecant.pos V.qp V.ql))

theorem new_gain : 0 < V.baseGain / (s * V.angle V.q) :=
  div_pos V.base_pos (mul_pos H.pos_s V.aq_pos)

theorem cancel {t : ℝ} (hh : V.h ≠ t) (ht : 0 < t) (hl : t < V.l) :
    dividend V.h V.γ (V.baseGain / (s * V.angle V.q)) V.d V.j (V.l / s) t =
      (V.h - t) * (V.γ - t - V.target s t) := by
  have h₀ := H.pos_s
  have ha := V.aq_pos
  have h₁ := sub_ne_zero.mpr hh
  have h₂ := sub_pos.mpr hl
  have h₃ := H.toSecant.pos ht hl
  have he : V.l / s - t = (V.l - s * t) / s := by field_simp
  unfold dividend target reduced adjust J
  rw [he]
  field_simp

end Raised

end SPR.N9.FreeRate.View
end
