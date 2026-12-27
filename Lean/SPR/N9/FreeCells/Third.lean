import SPR.N9.FreeCells.Omega
import SPR.N9.FreeCells.Refund

/-!
# The bounded axis data used by all subsequent tests
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

structure Third (a : Axes) (t : FreeUnit.Chart) : Prop where
  rho : t.ρ ≤ val a.rho
  pi : val a.pi ≤ t.π
  mass : t.μ ≤ val a.mass
  risk : val a.risk ≤ t.risk
  ch : val a.ch ≤ 1 / t.ch
  rlo : val a.rlo ≤ t.r₁
  T : t.T ≤ val a.T
  Tu : val a.T ≤ 1
  p0 : t.p₀ ≤ val a.p0
  omega : t.ω ≤ val a.omega

theorem third (h : Fits v t) (r : First f t) (u : Second p t) :
    Third (axes v f p) t :=
  ⟨rho_cap h r u,pi_min h r u,early_mass h r u,risk_lower p h r,charge_lower v r u,
    share_lower h r u,revised_T h r u,(left _ _).trans r.Tu,odd_gap h r u,move_upper h r u⟩

theorem pass_third (h : Fits v t) (r : First f t) (b : Third a t) :
    passAxes v f a = true := by
  rw [passAxes,Bool.and_eq_true]
  exact ⟨fit r.t0 b.T,strict h.need b.mass⟩

end SPR.N9.FreeCells
end
