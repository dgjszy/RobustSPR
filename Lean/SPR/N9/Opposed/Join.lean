import SPR.N9.Opposed.Narrow
import SPR.N9.Opposed.Direct

/-!
# The sign from the four contacts of the upper spectrum
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)


namespace Source

variable {L} (R : L.Source)

def ends {g : ℝ} (hg : 0 < g) : Ends R.window where
  a := L.left L.a
  q := L.left L.b
  r := L.left L.r
  s := L.left L.s
  ν := L.left (-g)
  m := L.right L.m
  H := L.right L.h
  L := L.right L.l
  Ar := L.lmono L.τr (L.rc.trans L.cu)
  rC := L.lmono L.rc L.cu
  Ca := L.lmono L.ca L.au
  aq := L.lmono L.ab L.bu
  qs := L.lmono L.bs L.su
  st := L.lone L.su
  νp := L.lpos ((neg_neg_of_pos hg).trans L.upos)
  νT := L.lmono (neg_neg_of_pos hg) L.upos
  Lp := L.rplus L.vl
  LP := L.rmono L.vp L.pl
  pm := L.rmono L.vm L.mp
  mH := L.rmono L.vh (L.hj.trans L.jm)
  Hb := L.rmono L.vy L.yh

theorem signs {g : ℝ} (hf : Form L.K L.a L.b L.m L.p g)
    {w : Weights} (hw : L.Sample L.E w) :
    (R.ends hf.pos).Data w ∧
    Contact L.Q L.v L.len ((R.ends hf.pos).k₁ w)
      ((R.ends hf.pos).k₂ w) ((R.ends hf.pos).k₃ w) := by
  have hu := hf.jet (L.lfac L.au) (L.lfac L.bu) (L.rfac L.vm) (L.rfac L.vp)
  have hv := L.P_jet.mul hw.jet
  obtain ⟨h₁,h₂⟩ := joint (L.ok.sheet false true) L.vpos L.Qend
    (show L.Q = L.K - L.P*L.E by rw [L.KQ,add_sub_cancel_right]) L.k_pos hu hv
  let e := R.ends hf.pos
  let h := R.window
  have hl : 2*(e.a+e.q-e.m-h.p)+e.ν =
      e.r+e.s-e.H-e.L+w.first h.T := by
    simp only [sub_eq_add_neg]
    exact h₁
  have hr : w.first h.T + e.δ = e.γ 1 := by
    simp only [Ends.δ,Ends.M,Ends.Y,Ends.γ,pow_one]
    linarith only [hl]
  have hc : Contact L.Q L.v L.len (e.k₁ w) (e.k₂ w) (e.k₃ w) := by
    change Contact _ _ _ (2*(e.a+e.q+ -e.m+ -h.p)+e.ν)
      (e.r^2+e.s^2+(-e.H)^2+(-e.L)^2+w.second h.T-
       (2*(e.a^2+e.q^2+(-e.m)^2+(-h.p)^2)+e.ν^2))
      (2*(e.a^3+e.q^3+(-e.m)^3+(-h.p)^3)+e.ν^3-
       (e.r^3+e.s^3+(-e.H)^3+(-e.L)^3+w.third h.T)) at h₂
    convert h₂ using 1
    · unfold Ends.k₁ Ends.Y
      linarith only [hl]
    · unfold Ends.k₂ Ends.γ Ends.X₂
      ring
    unfold Ends.k₃ Ends.γ
    ring
  exact ⟨⟨R.high,hr,hc.positive⟩,hc⟩

theorem positive :
    L.len^3 * L.Q.derivative.derivative.derivative.eval L.v >
      3*R.window.cut*L.len^2 * L.Q.derivative.derivative.eval L.v := by
  obtain ⟨g,hg⟩ := L.k_form
  obtain ⟨w,hw⟩ := L.sample false
  obtain ⟨ha,hb⟩ := R.signs hg hw
  exact hb.identity _ ha.bound

end Source

end Layout

end
end SPR.N9.Opposed

