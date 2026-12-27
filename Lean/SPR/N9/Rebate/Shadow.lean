import SPR.N9.Rebate.Both

/-!
# The two negative poles and the exact surplus
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

def ptr (t : ℝ) := 1 / L.x t
def shadow (t : ℝ) := L.atQ.N (-L.base t)

theorem shadow_eq {t : ℝ} (ht : t < L.a) :
    L.shadow t = 1 / L.scale * (1 / -L.raw t) := by
  have he : L.atQ.N (-L.base t) = -L.atQ.Y (L.base t) := by
    rw [RatioCost.Shift.N,RatioCost.Shift.Y,← neg_div]
    ring
  rw [shadow,he,L.atQ_eq ht.ne,L.x_eq,one_div,one_div,one_div,mul_inv,inv_neg,mul_neg]

theorem shadow_pos : 0 < L.shadow 0 := by
  have hn := div_neg_of_pos_of_neg (sub_pos.mpr L.aA) (sub_neg.mpr L.ap)
  exact div_pos (add_pos (neg_pos.mpr hn) L.atQ.zp) L.atQ.wp

theorem shadows (g : L.preferred) : L.shadow 0 < L.shadow L.r :=
  L.atQ.ninc (L.fan g).beta_gt

theorem shadow_ratio : L.shadow L.r / L.shadow 0 < L.surplus := by
  have h₀ : L.raw 0 = -L.a / L.q := by simp [raw]
  have e : L.shadow L.r / L.shadow 0 = L.a / L.q * (1 / -L.raw L.r) := by
    rw [L.shadow_eq L.ra,L.shadow_eq L.ap,
      mul_div_mul_left _ _ (one_div_pos.mpr L.scale_pos).ne',h₀,
      ← neg_div,neg_neg,div_div_eq_mul_div,div_one,mul_comm]
  have h : 1 < -L.raw L.z := by
    rw [raw,← div_neg,neg_sub,one_lt_div (sub_pos.mpr L.qz)]
    exact sub_lt_sub_left L.aq _
  have hp := neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr L.ra)
    (sub_pos.mpr (L.ra.trans L.aq)))
  rw [e,surplus]
  exact lt_mul_of_one_lt_right (mul_pos (div_pos L.ap L.qp) (one_div_pos.mpr hp)) h

end
end SPR.N9.Residues.Row
