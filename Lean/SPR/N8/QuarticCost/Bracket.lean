import SPR.N8.QuarticCost.Delta

/-!
# The bracket in the second reading, before combining the prices
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple

namespace Quote

variable {W : Window} (Q : Quote W)

def major (W : Window) := max (1+W.O) ((1+W.z)*W.O)

theorem alt (W : Window) : major W = 1 + W.O ∨ major W = (1 + W.z) * W.O :=
  max_choice _ _

theorem cpos (W : Window) : 0 < major W :=
  (add_pos zero_lt_one W.po).trans_le (le_max_left _ _)

def factor (W : Window) := major W/(1+W.O)
def bracket (W : Window) := W.Y-(65/64+W.a)+W.z*(W.P+W.Z-2*W.a+1)

theorem split (W : Window) : 1 ≤ factor W ∧ (1 + W.z) * W.O ≤ factor W * (1 + W.O) := by
  have ho := add_pos zero_lt_one W.po
  rw [factor,div_mul_cancel₀ _ ho.ne',le_div_iff₀ ho,one_mul]
  exact ⟨le_max_left _ _,le_max_right _ _⟩

theorem estimate (W : Window) :
    W.O * bracket W ≤ (1 + W.P) * (factor W * W.Z + W.z * W.O) := by
  obtain ⟨h₁,h₂⟩ := split W
  have hh : W.P+W.z*W.O ≤ factor W*(1+W.P) := by
    linarith only [h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr W.op)]
  unfold bracket
  linarith only [W.product,mul_le_mul_of_nonneg_right hh (W.pm.trans W.mz).le,
    mul_pos (mul_pos W.po W.zp) W.ap,W.po,mul_pos W.po W.ap]

theorem discounted (W : Window) :
    delta W * bracket W ≤ W.b * (factor W * W.Z + W.z * W.O) / (W.v + W.L) := by
  have hu := add_pos (vp W) (lp W)
  rw [delta,← bo,div_mul_eq_mul_div,div_le_div_iff₀ (mul_pos (pv W) hu) hu]
  linarith only [mul_le_mul_of_nonneg_left (estimate W) (mul_nonneg (bn W) hu.le)]

end Quote

end
end SPR.N8.QuarticCost
