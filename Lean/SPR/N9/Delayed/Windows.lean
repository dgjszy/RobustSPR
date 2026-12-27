import SPR.N9.Delayed.Chart

/-!
# Sixteen disjoint intervals including both sides of b and w
-/
namespace SPR.N9.Delayed
noncomputable section

open Polynomial Bands Ratio Shift
open SPR.N9.Terminal

namespace Chart
variable (C : Chart)

theorem high (t : ℝ) :
    C.Xw.eval t = C.hi*((t-C.r)*(t-C.s)*(t-C.h)*(t-C.l)) := by
  rw [Xw,taylor_eval,C.ok.hi_eval]
  unfold r s h l hi
  ring

theorem low (t : ℝ) :
    C.Vw.eval t = C.lo*((t-C.c)*(t-C.d)*(t-C.j)) := by
  rw [Vw,taylor_eval]
  conv => lhs; rw [C.ok.lo_factor]
  simp only [eval_mul,eval_C,eval_sub,eval_X]
  unfold c d j lo
  ring

theorem zc : C.z < C.c := C.zr.trans (C.ra.trans (C.aρ.trans C.ρc))
theorem cd : C.c < C.d :=
  sub_lt_sub_right (C.ok.mono 3 5 (by decide) (by decide) (by decide)) _
theorem dj : C.d < C.j :=
  sub_lt_sub_right (C.ok.mono 5 7 (by decide) (by decide) (by decide)) _
theorem lop : 0 < C.lo := by
  have hh : C.Vw.eval C.z < 0 := by
    rw [Vw,taylor_eval,z,sub_add_cancel]
    exact C.one.sign false
  rw [C.low] at hh
  have he := C.zc.trans C.cd
  exact pos_of_mul_neg_left hh (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (sub_neg.mpr C.zc) (sub_neg.mpr he))
    (sub_neg.mpr (he.trans C.dj))).le

theorem Fplus (t : ℝ) : (C.F true).eval t =
    C.lead true true * ((t-C.ρ)*(t-C.π)*(t-C.γ)*(t-C.δ)) := by
  rw [F,taylor_eval,C.ok.edge_eval]
  unfold ρ π γ δ lead
  ring

theorem Hplus (t : ℝ) : (C.H false).eval t =
    C.lead false false * (t*(t-C.ξ)*(t-C.K)*(t-C.N)) := by
  rw [H,taylor_eval,C.ok.edge_eval]
  unfold ξ K N lead zero
  ring

theorem Hminus (t : ℝ) : (C.H true).eval t =
    C.lead false true * ((t-C.ω)*(t-C.η)*(t-C.k)*(t-C.n)) := by
  rw [H,taylor_eval,C.ok.edge_eval]
  unfold ω η k n lead
  ring

end Chart

namespace Chart
variable (C : Chart)

theorem sign0 : Signed true (C.L.eval 0) := by
  rw [L,taylor_eval,zero_add]
  exact at_H C.ok false 0

theorem signω : Signed false (C.L.eval C.ω) := by
  rw [L,taylor_eval,ω,sub_add_cancel]
  exact at_H C.ok true 0

theorem signα : Signed false (C.L.eval C.α) := by
  rw [L,taylor_eval,α,sub_add_cancel]
  exact at_F C.ok C.lop false 0

theorem signz : Signed true (C.L.eval C.z) := by
  rw [L,taylor_eval,z,sub_add_cancel]
  exact contact C.ok C.one

theorem signa : Signed false (C.L.eval C.a) := by
  rw [L,taylor_eval,a,sub_add_cancel]
  exact contact C.ok C.two

theorem signρ : Signed true (C.L.eval C.ρ) := by
  rw [L,taylor_eval,ρ,sub_add_cancel]
  exact at_F C.ok C.lop true 0

theorem signη : Signed true (C.L.eval C.η) := by
  rw [L,taylor_eval,η,sub_add_cancel]
  exact at_H C.ok true 1

theorem signξ : Signed false (C.L.eval C.ξ) := by
  rw [L,taylor_eval,ξ,sub_add_cancel]
  exact at_H C.ok false 1

theorem signπ : Signed false (C.L.eval C.π) := by
  rw [L,taylor_eval,π,sub_add_cancel]
  exact at_F C.ok C.lop true 1

theorem signb : Signed false (C.L.eval C.b) := by
  rw [L,taylor_eval,b,sub_add_cancel]
  exact contact C.ok C.twoH

theorem signw : Signed true (C.L.eval C.w) := by
  rw [L,taylor_eval,w,sub_add_cancel]
  exact contact C.ok C.three

theorem signi : Signed true (C.L.eval C.i) := by
  rw [L,taylor_eval,i,sub_add_cancel]
  exact at_F C.ok C.lop false 1

theorem signK : Signed true (C.L.eval C.K) := by
  rw [L,taylor_eval,K,sub_add_cancel]
  exact at_H C.ok false 2

theorem signv : Signed false (C.L.eval C.v) := by
  rw [L,taylor_eval,v,sub_add_cancel]
  exact contact C.ok C.fourH

theorem signx : Signed true (C.L.eval C.x) := by
  rw [L,taylor_eval,x,sub_add_cancel]
  exact contact C.ok C.five

theorem signk : Signed false (C.L.eval C.k) := by
  rw [L,taylor_eval,k,sub_add_cancel]
  exact at_H C.ok true 2

theorem signY : Signed false (C.L.eval C.Y) := by
  rw [L,taylor_eval,Y,sub_add_cancel]
  exact at_F C.ok C.lop false 2

theorem signγ : Signed true (C.L.eval C.γ) := by
  rw [L,taylor_eval,γ,sub_add_cancel]
  exact at_F C.ok C.lop true 2

theorem signn : Signed true (C.L.eval C.n) := by
  rw [L,taylor_eval,n,sub_add_cancel]
  exact at_H C.ok true 3

theorem signy : Signed false (C.L.eval C.y) := by
  rw [L,taylor_eval,y,sub_add_cancel]
  exact contact C.ok C.six

theorem signp : Signed true (C.L.eval C.p) := by
  rw [L,taylor_eval,p,sub_add_cancel]
  exact contact C.ok C.seven

theorem signN : Signed false (C.L.eval C.N) := by
  rw [L,taylor_eval,N,sub_add_cancel]
  exact at_H C.ok false 3

theorem signδ : Signed false (C.L.eval C.δ) := by
  rw [L,taylor_eval,δ,sub_add_cancel]
  exact at_F C.ok C.lop true 3

theorem signq : Signed true (C.L.eval C.q) := by
  rw [L,taylor_eval,q,sub_add_cancel]
  exact contact C.ok C.sevenH

end Chart

namespace Chart
variable (C : Chart)

def lowEnd : Fin 16 → ℝ := ![0,C.α,C.z,C.a,C.η,C.b,C.w,C.π,C.K,C.v,C.x,C.Y,C.n,C.y,C.p,C.δ]
def highEnd : Fin 16 → ℝ := ![C.ω,C.z,C.a,C.ρ,C.b,C.w,C.ξ,C.i,C.v,C.x,C.k,C.γ,C.y,C.p,C.N,C.q]

theorem separate (i : Fin 15) : C.highEnd i.castSucc ≤ C.lowEnd i.succ := by
  fin_cases i
  · exact (C.ωα).le
  · exact le_rfl
  · exact le_rfl
  · exact (C.ρη).le
  · exact le_rfl
  · exact le_rfl
  · exact (C.ξπ).le
  · exact (C.iK).le
  · exact le_rfl
  · exact le_rfl
  · exact (C.kY).le
  · exact (C.γn).le
  · exact le_rfl
  · exact le_rfl
  · exact (C.Nδ).le

private theorem gap {p : ℝ[X]} {a b : ℝ} {s : Bool} (h : a < b)
    (ha : Signed s (p.eval a)) (hb : Signed (!s) (p.eval b)) :
    ∃ z, (a < z ∧ z < b) ∧ p.eval z = 0 := by
  cases s
  · exact intermediate_value_Ioo h.le p.continuous.continuousOn
      (show 0 ∈ Set.Ioo (p.eval a) (p.eval b) from ⟨ha,hb⟩)
  · exact intermediate_value_Ioo' h.le p.continuous.continuousOn
      (show 0 ∈ Set.Ioo (p.eval b) (p.eval a) from ⟨hb,ha⟩)

theorem root (i : Fin 16) :
    ∃ z, (C.lowEnd i < z ∧ z < C.highEnd i) ∧ C.L.eval z = 0 := by
  fin_cases i
  · exact gap (C.origin) C.sign0 C.signω
  · exact gap (C.αz) C.signα C.signz
  · exact gap (C.zr.trans C.ra) C.signz C.signa
  · exact gap (C.aρ) C.signa C.signρ
  · exact gap C.ηb C.signη C.signb
  · exact gap (C.bc.trans C.cw) C.signb C.signw
  · exact gap C.wξ C.signw C.signξ
  · exact gap C.πi C.signπ C.signi
  · exact gap (C.Kv) C.signK C.signv
  · exact gap (C.vd.trans C.dx) C.signv C.signx
  · exact gap (C.xk) C.signx C.signk
  · exact gap (C.Yγ) C.signY C.signγ
  · exact gap (C.ny) C.signn C.signy
  · exact gap (C.yj.trans C.jp) C.signy C.signp
  · exact gap (C.pN) C.signp C.signN
  · exact gap (C.δq) C.signδ C.signq

end Chart

end
end SPR.N9.Delayed
