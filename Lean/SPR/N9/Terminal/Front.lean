import SPR.N9.Terminal.Read

/-!
# The four windows before the second true upper root
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

/-- The terminal proof uses just the displayed signs, a degree bound,
and agreement modulo the corner with the two late contacts. -/
structure Chart extends Frame where
  b : ℝ
  πb : toFrame.π < b
  stop : ℝ
  bu : b < stop
  below : toFrame.s < stop
  above : stop < toFrame.K
  L : ℝ[X]
  bound : L.natDegree ≤ 16
  link : ∃ P : ℝ[X], L = toFrame.base + P * toFrame.sheet false true
  gate : Gateway L true toFrame.α (min toFrame.r toFrame.ρ) (max toFrame.r toFrame.ρ)
    toFrame.ξ
  sign0 : Signed true (L.eval 0)
  signω : Signed false (L.eval toFrame.ω)
  signα : Signed false (L.eval toFrame.α)
  signπ : Signed false (L.eval toFrame.π)
  signb : Signed true (L.eval b)
  signu : Signed false (L.eval stop)
  signK : Signed true (L.eval toFrame.K)
  signv : Signed false (L.eval toFrame.v)
  signx : Signed true (L.eval toFrame.x)
  signY : Signed false (L.eval toFrame.Y)
  signγ : Signed true (L.eval toFrame.γ)
  signy : Signed false (L.eval toFrame.y)
  signp : Signed true (L.eval toFrame.p)
  signN : Signed false (L.eval toFrame.N)
  signδ : Signed false (L.eval toFrame.δ)
  signq : Signed true (L.eval toFrame.q)

namespace Frame
variable (C : Frame)

theorem gateway_exists (o : Opening C.D) : Nonempty (Gateway C.base true C.α C.r C.ρ C.ξ) := by
  have hαη := C.αρ.trans C.ρη
  cases o with
  | early z a =>
    have hz : Signed true (C.base.eval (z.t-C.zero)) := by
      rw [base,taylor_eval,sub_add_cancel]
      exact contact C.ok z
    have ha : Signed false (C.base.eval (a.t-C.zero)) := by
      rw [base,taylor_eval,sub_add_cancel]
      exact contact C.ok a
    have hr := z.right 2 (by decide) (by decide)
    have ht := a.left 2 (by decide) (by decide)
    exact ⟨⟨_,_,_,_,_,sub_lt_sub_right (z.after true false 0 (by decide) (by decide)) _,
      le_rfl,sub_lt_sub_right (hr.trans ht) _,
      sub_lt_sub_right (a.before true true 0 (by decide) (by decide)) _,
      C.ρη.le,C.ηξ,sub_lt_sub_right ht _,C.ρη,hz,hz,ha,C.signρ,C.signη⟩⟩
  | late z a =>
    have hz : Signed false (C.base.eval (z.t-C.zero)) := by
      rw [base,taylor_eval,sub_add_cancel]
      exact contact C.ok z
    have ha : Signed true (C.base.eval (a.t-C.zero)) := by
      rw [base,taylor_eval,sub_add_cancel]
      exact contact C.ok a
    have hb : C.η < z.t-C.zero :=
      sub_lt_sub_right (z.after false true 1 (by decide) (by decide)) _
    have hc : z.t-C.zero < a.t-C.zero := sub_lt_sub_right
      ((z.right 3 (by decide) (by decide)).trans (a.left 3 (by decide) (by decide))) _
    exact ⟨⟨_,_,_,_,_,C.αρ,C.ρη.le,hb,hc,le_rfl,
      sub_lt_sub_right (a.before false false 1 (by decide) (by decide)) _,
      sub_lt_sub_right (z.left 2 (by decide) (by decide)) _,
      C.ρη.trans (hb.trans hc),C.signρ,C.signη,hz,ha,ha⟩⟩

def ordinary (three : Pin C.D 3 true) (o : Opening C.D) : Chart :=
  let G := (C.gateway_exists o).some
  ⟨C,three.t-C.zero,sub_lt_sub_right (three.after true true 1 (by decide) (by decide)) _,
    C.u,sub_lt_sub_right ((three.right 4 (by decide) (by decide)).trans
      (C.four.left 4 (by decide) (by decide))) _,C.su,C.ui.trans C.iK,C.base,C.baseDegree,⟨0,by simp⟩,
    ⟨G.z₀,G.z,G.a,G.e₀,G.e,G.az,G.zs,G.za,G.ae,G.es,G.ex,
      (min_le_left _ _).trans_lt G.ra,max_lt (G.ra.trans G.right) G.re,
      G.first,G.next,G.middle,G.before,G.last⟩,
    C.sign0,C.signω,C.signα,C.signπ,by
      rw [base,taylor_eval,sub_add_cancel]
      exact contact C.ok three,C.signu,C.signK,C.signv,C.signx,
    C.signY,C.signγ,C.signy,C.signp,C.signN,C.signδ,C.signq⟩

end Frame

namespace Chart
variable (C : Chart)
abbrev z := C.gate.z
abbrev a := C.gate.a
abbrev e := C.gate.e

end Chart

end
end SPR.N9.Terminal
