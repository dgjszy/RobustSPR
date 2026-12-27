import SPR.N9.PeakPlace.Place

/-!
# The normalized coordinates and the sign of every increment
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

namespace Place
variable (P : Place)

def u (a : ℝ) := P.t/(P.t-a)
def v (a : ℝ) := P.t/(a-P.t)
def e := P.u P.h-P.u P.y
def α := P.t*(P.t-P.L.m)/P.L.val P.t
def β := P.t^2/P.L.val P.t
def ν := P.t/(P.t+P.Λ)

theorem uu {a b : ℝ} (h : a < b) (hb : b < P.t) : P.u a < P.u b :=
  div_lt_div_of_pos_left P.tp (sub_pos.mpr hb) (sub_lt_sub_left h _)
theorem up {a : ℝ} (h : 0 < a) (ha : a < P.t) : 1 < P.u a :=
  (one_lt_div (sub_pos.mpr ha)).mpr (sub_lt_self _ h)
theorem vp {a : ℝ} (h : P.t < a) : 0 < P.v a := div_pos P.tp (sub_pos.mpr h)
theorem αp : 1 < P.α := by
  rw [α,one_lt_div P.lp]
  unfold SPR.N8.Twin.Pair.val SPR.N8.Twin.quad
  linarith only [P.radius,mul_lt_mul_of_pos_left P.jt P.mp]
theorem excess : 0 ≤ P.β-2*P.α+1 := by
  have h : P.β-2*P.α+1 = P.L.p/P.L.val P.t := by
    have := P.lp
    rw [α,β]
    field_simp
    unfold SPR.N8.Twin.Pair.val SPR.N8.Twin.quad
    ring
  rw [h]; exact (div_pos P.L.pp P.lp).le

def model : Model := by
  refine ⟨⟨⟨P.u P.y,P.e,P.v P.l,
    P.up (P.cp.trans (P.cd.trans (P.dx.trans P.xy))) P.yt,
    sub_pos.mpr (P.uu P.yh P.ht),P.vp P.tl⟩,
    P.u P.x,P.u P.d,P.u P.c,P.u P.τ,P.ν,P.α,P.β,P.up P.τp P.τt,
    P.uu (P.τr.trans P.rc) P.ct,P.uu P.cd P.dt,P.uu P.dx P.xt,P.uu P.xy P.yt,
    (div_pos P.tp (add_pos P.tp P.Λp)).le,P.αp,P.excess⟩,
    P.u P.r,P.u P.s,P.u P.j,P.v P.z,P.uu P.τr P.rt,P.uu P.rc P.ct,P.uu P.cs P.st,
    P.uu P.sd P.dt,?_,(P.vp P.tz).le,
    (div_lt_div_of_pos_left P.tp (sub_pos.mpr P.tl) (sub_lt_sub_right P.lz _)).le⟩
  change P.u P.y+P.e < P.u P.j
  unfold e; rw [add_sub_cancel]; exact P.uu P.hj P.jt

theorem p_eq : P.model.p = P.u P.h := add_sub_cancel _ _

end Place
end
end SPR.N9.PeakPlace
