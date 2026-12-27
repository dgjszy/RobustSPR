import SPR.N9.Span45.Transfer

/-!
# How much of the common price is available at either central root
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

variable {t : ℝ}

theorem middleStep :
    L.gain L.β = - Real.log (L.left L.β - 1) := by
  have h₁ := sub_pos.mpr L.βv
  have h₂ := sub_pos.mpr (L.ui.trans L.iβ)
  have he : L.left L.β - 1 = (L.β-L.u)/(L.v-L.β) := by
    unfold left len
    field_simp
    ring
  rw [he,Real.log_div h₂.ne' h₁.ne',gain,step,changeLog,
    show L.u-L.β = -(L.β-L.u) by ring,Real.log_neg_eq_log,neg_sub]

theorem beta : 0 < L.left L.β - 1 := by
  rw [sub_pos,left,lt_div_iff₀ (sub_pos.mpr L.βv),one_mul,len]
  exact sub_lt_sub_left (L.ui.trans L.iβ) _

theorem next_pos (h : t = L.h ∨ t = L.γ) : L.v < t := by
  rcases h with rfl|rfl
  · exact L.vh
  exact L.vγ

theorem debit (h : t = L.h ∨ t = L.γ) :
    L.top*(L.right t + L.left L.β) < (1+L.right t)*(L.capital-1) := by
  have h₁ := L.transfer h
  rw [L.middleStep,L.rstep (L.next_pos h)] at h₁
  have hb := L.beta
  have hp := add_pos one_pos (L.rplus (L.next_pos h))
  have he : L.top*(L.left L.β-1) < (1+L.right t)*(L.bot*(1+L.top)) := by
    apply (Real.log_lt_log_iff (mul_pos L.top_pos hb)
      (mul_pos hp (mul_pos L.bot_pos L.top_one))).mp
    rw [Real.log_mul L.top_pos.ne' hb.ne',Real.log_mul hp.ne'
      (mul_pos L.bot_pos L.top_one).ne',Real.log_mul L.bot_pos.ne' L.top_one.ne']
    linarith only [h₁]
  unfold capital
  linarith only [he]

end
end SPR.N9.Across45.Layout
