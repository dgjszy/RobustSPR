import SPR.N9.FreeReturn.Advance

/-!
# The next state still contains the given real point of the original chart
-/

noncomputable section
namespace SPR.N9.FreeReturn
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}
open FreeRates
variable {z : Slope}
open FreeGradient
variable {H : ℕ} {c : Budget}
open FreeFees
variable {g : Advance}

theorem update {l k : ℕ} (h : Fits v t) (r : First f t) (u : Second p t) (b : Third a t)
    (d : Fourth j t) (q : Seventh c t) (e : Eighth g t)
    (hl : val l < t.r) (hk : t.r ≤ val k) (hu : val k ≤ 1) :
    Fits (FreeCalc.next v f p a j c g l k) t :=
  ⟨⟨h.q,h.Q,r.t0,b.T,r.m,r.M,u.s,h.S,h.d,r.D,h.x,d.X,h.b,u.B,
    b.Tu,r.Mu,h.Su,r.Du,d.Xu,u.Bu⟩,r.a,e.A,e.Au,e.u,e.uu,e.et,q.need,d.mass,d.delta,
    e.total,hl,hk,hu⟩


end SPR.N9.FreeReturn
end
