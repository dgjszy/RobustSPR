import SPR.N9.HighBill.Shift

/-!
# The fee covers the linear growth of the largest possible gain
-/
namespace SPR.N9.HighBill
noncomputable section

open PairBridge RightEven SecPair TwinFee

namespace Table
variable (P : Frame)

def K (two : Bool) := 1 / P.U + rate P two
def J (two : Bool) := 1 / u P + P.U / u P * start P two
def width (two : Bool) := (P.q - P.N) * K P two + (P.N - P.p) * J P two

def income (two : Bool) := u P * P.U * width P two /
  (P.gap * Desk.a P * P.q * allowance P two)

def expense := P.d * (1 - Desk.z P) / (P.V * P.g^2)

def spaced := (P.q - P.N) * w P ≤ (P.N - P.p) * s P

theorem allowance_pos (two : Bool) : 0 < allowance P two := by
  cases two
  · exact P.qp
  exact mul_pos P.Vp (mul_pos (mul_pos P.hp P.Lp) P.ap)

theorem capacity (two : Bool) (h : spaced P) : expense P ≤ income P two := by
  have hm := (linear P two h).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (slope P two) (sub_pos.mpr P.Nq).le)
      (mul_le_mul_of_nonneg_left (rising P two) (sub_pos.mpr P.pN).le))
    (mul_pos (up P) P.Up).le)
  change _ ≤ u P * P.U * width P two at hm
  rw [income,le_div_iff₀ (mul_pos (mul_pos (mul_pos P.pos (Desk.ap P)) P.qp)
    (allowance_pos P two))]
  exact le_trans (le_of_eq (by unfold price expense; ring)) hm

theorem income_positive (two : Bool) : 0 < income P two := by
  have h₀ : 0 ≤ rate P two ∧ 0 ≤ start P two := by
    cases two
    · exact ⟨P.base.slope,P.base.sec⟩
    exact ⟨P.more.slope,P.more.sec⟩
  have hv := P.Up
  have hu := up P
  have hq := sub_pos.mpr P.Nq
  have hp := sub_pos.mpr P.pN
  have h₁ := h₀.1
  have h₂ := h₀.2
  have hw : 0 < width P two := by unfold width K J; positivity
  exact div_pos (mul_pos (mul_pos hu hv) hw)
    (mul_pos (mul_pos (mul_pos P.pos (Desk.ap P)) P.qp) (allowance_pos P two))

end Table

end
end SPR.N9.HighBill
