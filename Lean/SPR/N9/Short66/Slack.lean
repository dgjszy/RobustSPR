import SPR.N9.Twin66.Source
import SPR.N9.Short66.Terms

/-!
# The part of the pole budget left after charging the quartic
-/
namespace SPR.N9.Short66
noncomputable section

open Twin66 Twin66.Gaps
variable {G : Gaps} (S : Source G)

def charge (G : Gaps) := G.B/G.a
def budget := G.ℓ-G.g-S.c
def free := budget S - charge G

theorem cp : 0 < S.c := (div_pos G.sp G.vp).trans S.sc
theorem below_c : G.σ < G.V*S.c := by
  rw [mul_comm]
  exact (div_lt_iff₀ G.vp).mp S.sc

theorem charge_nn : 0 ≤ charge G := div_nonneg G.Bp G.ap.le

theorem scale : G.a*charge G = G.B := mul_div_cancel₀ _ G.ap.ne'

include S

theorem charge_bound : charge G ≤ G.q-G.i := by
  apply le_of_mul_le_mul_left _ G.ap
  rw [scale]
  linarith only [G.aq,mul_lt_of_lt_one_left G.ip (a1 S.toCoeffs)]

theorem budget_lt : budget S < G.ℓ := by
  unfold budget
  linarith only [G.gp,cp S]

theorem left_over : 2*G.w + (G.q-G.i) < budget S := by
  unfold budget
  linarith only [S.price₁,S.kl]

theorem wfree : 2*G.w < free S := by
  unfold free
  linarith only [left_over S,charge_bound S]

theorem ifree : 2*G.i < free S := by linarith only [wfree S,G.iw]
theorem free_pos : 0 < free S := by linarith only [wfree S,G.wp]

theorem cn : charge G < budget S := sub_pos.mp (free_pos S)
theorem np : 0 < budget S := charge_nn.trans_lt (cn S)
theorem free_lt : free S < 1 := by
  unfold free
  linarith only [budget_lt S,G.l1,charge_nn (G := G)]

theorem raise_gain {y : ℝ} (hy : y ≤ G.Y) : G.a ≤ boost y (charge G) G.V := by
  have := charge_nn (G := G)
  have := G.vp
  rw [boost,le_div_iff₀ (by positivity)]
  linarith only [congrArg (fun x => 3*G.V*x) (scale (G := G)),gain S.toCoeffs,
    mul_le_mul_of_nonneg_right (hy.trans (yR S.toCoeffs).le) (charge_nn (G := G)),
    mul_le_mul_of_nonneg_left (charge_bound S) G.Rp.le]

end
end SPR.N9.Short66
