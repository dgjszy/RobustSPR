import SPR.N9.SixthSlope.Slope

/-!
# The first weak root and the last lower root limit the two early prices
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem ρπ : M.ρ < M.π := M.ρη.trans (M.ηξ.trans M.ξπ)
theorem rρ : M.r < M.ρ := M.rb.trans M.bρ

theorem wide_i : M.ρ + M.π < M.i := by
  have hr := M.init.trans_lt (M.ar.trans M.rρ)
  have hp := hr.trans M.ρπ
  have hi := hp.trans M.πi
  have hl := M.ig.trans M.gγ
  have hd := M.ig.trans M.gδ
  have hu := M.mono_width false le_rfl hi.le
  change M.E.eval 0 ≤ M.E.eval M.i at hu
  simp only [M.E_at,M.G_eval M.i,sub_self,zero_mul,mul_zero,sub_zero,M.F_high] at hu
  have he := le_of_mul_le_mul_left hu (M.top false true)
  simp only [zero_sub,← neg_sub M.γ M.i,← neg_sub M.δ M.i,
    mul_neg,neg_mul,neg_neg] at he
  have hm := mul_lt_mul_of_pos_left (mul_lt_mul
    (sub_lt_self M.γ hi) (sub_lt_self M.δ hi).le (sub_pos.mpr hd) (hi.trans hl).le)
    (mul_pos (sub_pos.mpr (M.ρπ.trans M.πi)) (sub_pos.mpr M.πi))
  rw [← mul_assoc,← mul_assoc] at hm
  have hs := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right
    (he.trans_lt hm) (hi.trans hd).le) (hi.trans hl).le
  apply lt_of_mul_lt_mul_right _ hi.le
  linarith only [hs]

theorem twice_r : 2*(M.r-M.a) < M.i-M.a := by
  linarith only [M.wide_i,M.rρ,M.ρπ,M.init]

theorem last_ratio : (M.n-M.a)*(M.d-M.i) < (M.d-M.a)*(M.g-M.i) := by
  have he : M.fee M.i + M.fee M.n < M.fee M.d := by
    have h₁ : M.fee M.z < 0 := step_neg M.ag M.gz
    have h₂ : M.fee M.o < 0 := step_neg M.ag M.go'
    linarith only [M.tight_pair,h₁,h₂]
  simp only [M.charge,gap_symm M.g M.i,gap_symm M.g M.d] at he
  have hn := M.ag.trans M.gn
  have h₁ := ((Tag.up M.ig).mul (Tag.up M.gn)).mul (Tag.up M.ad)
  have h₂ := ((Tag.up M.ai).mul (Tag.up hn)).mul (Tag.up M.dg)
  have hx := mul_pos (mul_pos (sub_pos.mpr M.ai) (sub_pos.mpr hn)) (sub_pos.mpr M.dg)
  have hm := lt_of_not_ge fun h ↦ (show _ < _ from
    (show gap M.i M.g + gap M.g M.n + gap M.a M.d <
      gap M.a M.i + gap M.a M.n + gap M.d M.g by linarith only [he])).not_ge
      (by rw [← h₁.value,← h₂.value]; exact Real.log_le_log hx h)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr M.ag).le
  linarith only [hm]

end
end SPR.N9.LastSeven.Face
