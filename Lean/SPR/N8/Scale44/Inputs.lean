import SPR.N8.Scale44.Model
import SPR.N8.Scale44.Rate

/-!
# Combining early estimates with the two charges and the cubic
-/

namespace SPR.N8.Scale44

open Polynomial

noncomputable section

open Price44

variable {G : Geometry} {σ : ℝ} (E : Early G) (H : G.Charges σ)

/-- Retain the real slope even when the final charge has a different degree. -/
def calibrated (E : Early G) (hs : 0 < σ) (hs₁ : σ < 1) : Model := by
  have hk : G.k < G.P σ := lt_add_of_pos_right _ (mul_pos G.vp hs)
  have hv : G.P σ ≤ 1 + G.v :=
    add_le_add G.kl.le (mul_lt_of_lt_one_right G.vp hs₁).le
  exact ⟨G.i,G.b,G.J,G.δ,G.H,G.t,G.z,G.w,G.μ,G.V,G.F,G.P σ,G.g,G.k,G.bp,G.bi,G.ia,
    G.zp,G.zb,G.tpos,G.tj,G.J1,G.δp,G.δ1,E.μp,G.Hp,E.muH,G.wp,G.wb,G.Fp,
    G.kp.trans hk,G.kp,G.kl,hk,G.vk.trans hk,hv,G.gp,G.te,G.we,G.Vp,E.V₂,G.f_bound⟩

/-- All tests take the same real point, even on a subdivision boundary. -/
theorem common (hs : 0 < σ) (hs₁ : σ < 1) : EarlyInputs (calibrated E hs hs₁) := by
  constructor
  all_goals
    dsimp only [Model.left,Model.right,Model.psi,Model.j,Model.dB,Model.alpha,
      Model.rho,Model.v,Model.l,Model.u,Model.m,calibrated]
    try simp only [G.m_eq,G.u_eq,G.l_eq,G.alpha_eq]
  · exact E.near
  · exact E.offset.le
  · exact E.room.le
  · exact E.alpha_pos
  · exact E.rate
  · exact E.slope.le
  · exact G.g₁
  · exact G.g₂
  · simpa only [Geometry.lower,Geometry.top,mul_assoc] using E.g₃

def model (E : Early G) (H : G.Charges σ) := calibrated E H.pos H.lt

/-- The octic specialization of the common charges. -/
theorem inputs : Inputs (model E H) := by
  refine ⟨common E H.pos H.lt,?_,?_,?_,?_⟩
  all_goals
    dsimp only [Model.left,Model.right,Model.psi,Model.j,Model.dB,Model.theta,
      Model.v,Model.l,Model.m,model,calibrated]
    try simp only [G.m_eq,G.l_eq,G.theta_eq]
  · exact H.first
  · exact H.second
  · exact H.sign
  · exact H.cubic

end
end SPR.N8.Scale44
