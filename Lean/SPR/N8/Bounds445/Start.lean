import SPR.N8.Bounds445.Conditions

/-!
# Finite enclosure for both choices of sign
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

open Window445

theorem keep₁ : Lo keep ε := by norm_num [Lo, val, keep, unit, ε, Window445.count]
theorem keep₂ : Lo keep (ε^2) := by norm_num [Lo, val, keep, unit, ε, Window445.count]
theorem h1 (P : Profile) : P.G.H ≤ 1 := by linarith only [P.early.muH,P.early.μp]
theorem zhalf (P : Profile) : P.G.z ≤ 1/2 := by
  linarith only [P.G.zb,P.G.bi,P.G.ia]
theorem whalf (P : Profile) : P.G.w ≤ 1/2 := by
  linarith only [P.G.a1,Early445.half P.early]

theorem slackL (V : Conditions P) : Hi slack P.lam₀ := by
  have hh := V.first
  norm_num [ε,Window445.count] at hh
  refine ⟨P.lamp.le,?_⟩
  norm_num [slack,val,unit]
  linarith only [hh]

theorem slackR (V : Conditions P) : Hi slack P.r :=
  (slackL V).to P.rpos.le (by
    linarith only [lam P,mul_pos P.lamp P.G.ip])

theorem initialFit (V : Conditions P) (p : Bool)
    (hp : if p then 0 ≤ P.U else P.U ≤ 0) :
    Fits P (initial p) := by
  have hh : Hi half (1/2) := ⟨by norm_num, vhalf.ge⟩
  refine ⟨hp, ?_, Hi.one.to P.G.ip.le P.G.i1.le, Lo.zero P.G.bp.le,
    Hi.one.to P.G.bp.le P.G.b1.le, Lo.zero P.G.δp.le, Hi.one.to P.G.δp.le P.G.δ1.le,
    Lo.zero P.G.Jpos.le, Hi.one.to P.G.Jpos.le P.G.J1.le, Lo.zero P.G.Hp.le,
    Hi.one.to P.G.Hp.le (h1 P), Lo.zero P.xnn, ?_, Lo.zero P.G.tpos.le,
    Hi.one.to P.G.tpos.le (t1 _), Lo.zero P.rpos.le, slackR V, Lo.zero P.lamp.le, slackL V,
    Lo.zero P.χp.le, ?_, Lo.zero P.G.zp.le, hh.to P.G.zp.le (zhalf P), Lo.zero P.Mp.le,
    Hi.one.to P.Mp.le P.M1.le, Lo.zero P.np.le, Hi.one.to P.np.le (n1 P),
    Lo.zero P.Vp.le, ?_, Lo.zero P.G.kp.le, Hi.one.to P.G.kp.le P.G.kl.le,
    Lo.zero P.unn, Hi.one.to P.unn P.u1, hh.to P.G.wp.le (whalf P),
    Hi.one.to P.fp.le P.f1.le, ?_, ?_⟩
  · exact (show Lo (unit/1000) ((1:ℝ)/1000) by norm_num [Lo,val,unit]).to V.threshold.le
  · cases p
    · change Hi 0 P.xp
      change P.U ≤ 0 at hp
      exact ⟨P.xnn,by rw [vzero]; exact max_le (div_nonpos_of_nonpos_of_nonneg hp P.np.le) le_rfl⟩
    · exact Hi.one.to P.xnn P.xp1
  · exact (Hi.one.times 200).to P.χp.le (by simpa using V.enclosure)
  · exact (Hi.one.times 25).to P.Vp.le (by simpa using V.mass)
  · exact (Hi.one.times 2).to P.G.Fp.le (by simpa using Limits445.F2 P)
  · exact (Hi.one.times 2).to P.G.Up.le (by simpa using Limits445.U2 P)

end Fits

end
end SPR.N8.Bounds445
