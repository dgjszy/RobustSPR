import SPR.N9.FreeCalc.Budget

/-!
# Updating the width, displacement and first even root
-/

namespace SPR.N9.FreeCalc
open Dyadic
open SingleCalc (pre post sqD sqU rootD rootU)
open WindowCalc (cap)

structure Advance where
  total : ℕ
  et : ℕ
  u : ℕ
  A : ℕ

def advance (v : State) (f : Range) (p : Gaps) (a : Axes) (h : Head) (c : Budget) : Advance :=
  let total := hi v.total (c.hc + c.pr)
  let et := stop a.rho total h.et
  let u := lo h.u (mulU (scale - c.err) (stop h.X c.err et))
  let rp := mulU h.mass (scale - c.pr)
  let low := divD (mulD (scale - f.W) v.q) (scale + v.q)
  let threshold := scale - divD (divD c.hc h.mass) (scale - low)
  let up := mulU f.W threshold
  let A := lo (lo f.A (cap (post f.D p.kap rp) c.hc)) (cap up (up + scale - f.W))
  ⟨total,et,u,A⟩

def next (v : State) (f : Range) (p : Gaps) (a : Axes) (h : Head) (c : Budget)
    (g : Advance) (rl rh : ℕ) : State :=
  ⟨⟨v.q,v.Q,f.t,a.T,f.m,f.M,p.s,v.S,v.d,f.D,v.x,h.X,v.b,p.B⟩,
    f.a,g.A,g.u,g.et,c.need,h.mass,h.delta,g.total,rl,rh⟩


end SPR.N9.FreeCalc
