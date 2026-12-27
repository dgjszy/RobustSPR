import SPR.N9.Summit.Scene

/-!
# Use the actual chord to move the angle
-/
namespace SPR.N9.Summit
noncomputable section

open RatioCost Crest Twin
namespace Scene
variable (U : Scene)

def logSlope (x : ℝ) :=
  Real.log (x - -U.P.δ) - Real.log (x - -U.P.β) +
  (Real.log (x - U.P.D) - Real.log (x - 1)) +
  (Real.log (x - U.P.C) - Real.log (x - U.P.σ))

theorem measure {x : ℝ} (hx : 0 < x) (hd : x < U.P.D) :
    0 < U.slope x ∧ Real.log (U.slope x) = U.logSlope x := by
  have h₁ := add_pos hx U.P.dp
  have h₂ := add_pos hx (U.P.dp.trans U.P.db)
  have h₃ := sub_pos.mpr hd
  have h₄ := sub_pos.mpr (hd.trans U.P.d1)
  have h₅ := sub_pos.mpr ((hd.trans U.P.d1).trans U.P.s1)
  have h₆ := sub_pos.mpr ((hd.trans U.P.d1).trans U.P.c1)
  have hu := div_pos h₁ h₂
  have hv := div_pos h₃ h₄
  have hw := div_pos h₆ h₅
  refine ⟨mul_pos (mul_pos hu hv) hw,?_⟩
  have hl (e : ℝ) : Real.log (x - e) = Real.log (e - x) := by
    rw [← neg_sub e x,Real.log_neg_eq_log]
  rw [slope,logSlope,Real.log_mul (mul_pos hu hv).ne' hw.ne',Real.log_mul hu.ne' hv.ne',
    Real.log_div h₁.ne' h₂.ne',Real.log_div h₃.ne' h₄.ne',Real.log_div h₆.ne' h₅.ne',
    sub_neg_eq_add,sub_neg_eq_add,hl U.P.D,hl 1,hl U.P.C,hl U.P.σ]

theorem descending : U.slope U.P.G < U.slope U.P.F := by
  obtain ⟨hg,eg⟩ := U.measure U.P.gp (U.gf.trans U.P.fd)
  obtain ⟨hf,ef⟩ := U.measure U.P.fp U.P.fd
  rw [← Real.log_lt_log_iff hg hf,eg,ef]
  have h := U.rise
  unfold phi line chord at h
  unfold logSlope
  linarith only [h]

theorem fee_eq {x : ℝ} (hx : 0 < x) (hd : x < U.P.D) :
    U.slope x = U.k * Crest.fee (1 - U.P.D) U.k U.μ (1 - x) *
      ((U.P.C - x) / (U.P.σ - x)) := by
  have ht := add_pos hx (U.P.dp.trans U.P.db)
  have hp := U.δp
  have hq := U.βp
  have hu := sub_pos.mpr (hd.trans U.P.d1)
  have he : 1 - U.k * U.μ * (1 - x) = (x + U.P.β) / (1 + U.P.β) := by
    rw [k,μ]
    field_simp
    ring
  rw [slope,Crest.fee,he]
  congr 1
  rw [k,μ]
  field_simp
  ring

end Scene
end
end SPR.N9.Summit
