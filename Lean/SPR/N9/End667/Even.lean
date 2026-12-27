import SPR.N9.Project667.Compare

/-!
# The cubic cost of the actual quartic even width at its two upper roots
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem γδ : M.γ < M.δ := M.γy.trans (M.yN.trans M.Nδ)
theorem δn : M.δ < M.n := M.δm.trans (M.mq.trans M.qn)
theorem γp : 0 < M.γ := M.init.trans_lt M.aγ
theorem ak : M.a < M.k := M.ag.trans M.gk

theorem read_even {t : ℝ} (ht : M.k < t) (hn : t < M.n)
    (hz : (M.F true).eval t = 0) :
    Real.log (M.E.eval t) = Real.log t + (Real.log ((M.D.A false false).coeff 4) +
      (gap M.i t + gap M.k t + gap t M.n)) := by
  rw [M.E_at,hz,zero_sub,M.G_eval,Real.log_neg_eq_log]
  exact ((Tag.same (M.gp.trans (M.gk.trans ht))).mul
    ((Tag.same (M.top false false)).mul (((Tag.up (M.ig.trans (M.gk.trans ht))).mul
      (Tag.up ht)).mul (Tag.down hn)))).value

theorem two_even :
    gap M.i M.δ + gap M.k M.δ + gap M.δ M.n - 3*gap M.a M.δ ≤
    gap M.i M.γ + gap M.k M.γ + gap M.γ M.n - 3*gap M.a M.γ := by
  have hd : M.E.natDegree ≤ 4 := natDegree_sub_le_of_le (M.edge false true) (M.edge false false)
  have hw := (coeff_bounds (M.widths false) hd M.γp M.γδ
    (M.positive_width false M.γp.le)).2
  have hh : step M.γ M.δ 0 ≤ step M.γ M.δ M.a := by
    rcases M.init.eq_or_lt with h|h
    · change (0 : ℝ) = M.a at h
      rw [h]
    exact (step_left M.γδ h M.aγ).le
  norm_num only [Nat.cast_ofNat] at hw
  rw [growth,changeLog,M.read_even (M.kγ.trans M.γδ) M.δn (M.root false true 3),
    M.read_even M.kγ (M.γδ.trans M.δn) (M.root false true 2)] at hw
  simp only [step,changeLog,sub_zero] at hw hh
  unfold gap at *
  linarith only [hw,hh]

theorem even_log :
    gap (M.pr M.i) (M.pr M.δ) + gap (M.pr M.k) (M.pr M.δ) + gap (M.pr M.δ) (M.pr M.n) ≤
    gap (M.pr M.i) (M.pr M.γ) + gap (M.pr M.k) (M.pr M.γ) + gap (M.pr M.γ) (M.pr M.n) := by
  have he := M.two_even
  have hi := M.ig.trans M.gγ
  rw [M.log_gap M.ai M.aδ (hi.trans M.γδ).ne,M.log_gap M.ak M.aδ (M.kγ.trans M.γδ).ne,
    M.log_gap M.aδ M.an M.δn.ne,M.log_gap M.ai M.aγ hi.ne,M.log_gap M.ak M.aγ M.kγ.ne,
    M.log_gap M.aγ M.an (M.γδ.trans M.δn).ne] at he
  linarith only [he]

end
end SPR.N9.LastSeven.Face
