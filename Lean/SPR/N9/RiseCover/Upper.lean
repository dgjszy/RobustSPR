import SPR.N9.RiseCover.Fee
import SPR.N9.RiseCover.Bound

/-!
# Upper endpoints for the two high factors

The first replacement uses the fourth-row bill. Its positivity forces
the constant term of the numerator to be positive as well.
-/

noncomputable section
namespace SPR.N9.RiseCover

namespace Cell
variable (b : Cell ℝ)
def high (u : ℝ) := 1 - u - (1 - (b.P - b.d) * u) * b.F / b.C
def rate := 1 / (1 + b.P) * b.Y * (if b.strong then 1 else b.Y)
end Cell

namespace Inside
variable {s : State} {b : Cell ℝ} (h : Inside s b) (q : Charge s)
include h

theorem posU : 0 < 1 - b.P * q.u :=
  sub_pos.mpr ((mul_lt_of_lt_one_right h.up_pos (q.ux.trans s.xi)).trans h.up_lt)

theorem gate : 0 < 1 - (b.P - b.d) * q.u := by
  linarith only [h.posU q,mul_nonneg h.nd q.up.le]

theorem Fn : 0 ≤ b.F := mul_nonneg (sq_nonneg _) (add_pos one_pos h.lp_pos).le

theorem F_le : b.F ≤ (1 - s.x) ^ 2 * (1 + s.p) := by
  have hu := sub_nonneg.mpr h.ux
  unfold Cell.F
  exact mul_le_mul (pow_le_pow_left₀ hu (sub_le_sub_left h.xM.le 1) 2)
    (add_le_add_right h.lo 1) (add_pos one_pos h.lp_pos).le (sq_nonneg _)

theorem high_le : q.A ≤ b.high q.u := by
  have h₁ : 1 - (b.P - b.d) * q.u ≤ 1 - (s.p - s.d) * q.u :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_le_sub h.hi.le h.dm) q.up.le) _
  have h₂ := mul_le_mul h₁ h.F_le h.Fn ((h.gate q).le.trans h₁)
  have h₃ : 0 ≤ 1 - q.u - q.A := by
    apply nonneg_of_mul_nonneg_right _ s.cp
    linarith only [q.al,h₂,mul_nonneg (h.gate q).le h.Fn]
  rw [Cell.high,le_sub_comm,div_le_iff₀ h.Cp]
  linarith only [q.al,h₂,mul_le_mul_of_nonneg_left h.c_cap h₃]

theorem high_pos : 0 < b.high q.u := q.ap.trans_le (h.high_le q)
theorem high_unit : b.high q.u ≤ 1 := by
  unfold Cell.high
  exact (sub_le_self _ (div_nonneg (mul_nonneg (h.gate q).le h.Fn) h.Cp.le)).trans
    (sub_le_self _ q.up.le)

theorem Bpos : 0 < b.X - q.u := sub_pos.mpr (q.ux.trans h.xM)
theorem Bunit : b.X - q.u ≤ 1 := (sub_le_self _ q.up.le).trans h.ux

include q in
theorem apos : 0 < b.A := by
  have hh := h.high_pos q
  rw [Cell.high,sub_pos,div_lt_iff₀ h.Cp] at hh
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr (q.ux.trans s.xi).le)
  unfold Cell.A
  linarith only [hh,mul_nonneg (mul_nonneg
    (sub_nonneg.mpr ((sub_le_self b.P h.nd).trans h.up_lt.le)) q.up.le) h.Fn]

theorem E_le : b.E ≤ b.P := by
  have hi : 0 ≤ b.drop := mul_nonneg (le_max_left _ _) h.Wpos.le
  rw [Cell.E,div_le_iff₀ (sub_pos.mpr h.drop_lt)]
  linarith only [mul_le_of_le_one_left hi h.up_lt.le]

end Inside
end SPR.N9.RiseCover
end
