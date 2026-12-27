import SPR.N9.Bend.OddCost

/-!
# Switching the odd edge at the true third contact
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


theorem au : L.a < L.u := L.ac.trans L.cu
theorem H₀p : 0 < L.H.eval L.a := L.ok.first true false L.aη
theorem H₁p : 0 < L.H₁.eval L.a := L.ok.first true true L.aξ
theorem uA : L.u < L.A := L.uξ.trans L.ξA
theorem ud : L.u < L.d := L.uA.trans L.Ad
theorem uh : L.u < L.h := L.uA.trans L.Ah
theorem uZ : L.u < L.Z := L.uh.trans L.hZ
theorem ηu : L.η < L.u := L.ηb.trans (L.bc.trans L.cu)
theorem uN : L.u < L.N := L.uA.trans L.AN
theorem Nδ : L.N < L.δ := L.ok.bands true true false true 2 3 (by decide)
theorem NW : L.N < L.W₄ := L.ok.upper true true (by decide)

abbrev stepU (x : ℝ) := step L.a L.u x

theorem switch :
    growth L.a L.u L.X + growth L.a L.u L.F₁ + Real.log (L.H.eval L.a) =
    L.stepU 0 + growth L.a L.u L.C + growth L.a L.u L.H₁ + Real.log (L.H₁.eval L.a) := by
  have hx := (L.left.sign false).ne
  have hy := (L.early.sign false).ne
  have hc := (L.left.sign true).ne
  have hd := (L.early.sign true).ne
  have ha : L.X.eval L.a * L.F₁.eval L.a = -(L.a * L.C.eval L.a * L.H.eval L.a) := by
    simpa only [eval_mul,eval_X] using L.left.balance_row true false (by decide) (by decide)
  have hu : L.X.eval L.u * L.F₁.eval L.u = -(L.u * L.C.eval L.u * L.H₁.eval L.u) := by
    simpa only [eval_mul,eval_X] using L.early.balance_row true true (by decide) (by decide)
  have he := change_mul hx hy (L.left.ne L.ok false true (by decide))
    (L.early.ne L.ok false true (by decide))
  change changeLog (L.X.eval L.a * L.F₁.eval L.a) (L.X.eval L.u * L.F₁.eval L.u) =
    growth L.a L.u L.X + growth L.a L.u L.F₁ at he
  rw [← he,ha,hu,change_neg,
    change_mul (mul_ne_zero L.ap.ne' hc) (mul_ne_zero L.early.pos.ne' hd) L.H₀p.ne'
      (L.early.ne L.ok true true (by decide)),change_mul L.ap.ne' L.early.pos.ne' hc hd]
  simp only [growth,stepU,step,sub_zero,changeLog]
  ring

theorem balanceU :
    L.stepU L.r + L.stepU L.s + L.stepU L.h + L.stepU L.l +
      (L.stepU L.ρ + L.stepU L.π + L.stepU L.γ + L.stepU L.δ) + Real.log (L.H.eval L.a) =
    L.stepU 0 + (L.stepU L.c + L.stepU L.d + L.stepU L.j + L.stepU L.z) +
      (L.stepU L.ξ + L.stepU L.A + L.stepU L.N + L.stepU L.W₄) + Real.log (L.H₁.eval L.a) := by
  have hh (e : Bool) (hx : (L.D.P e).eval L.a ≠ 0) (hy : (L.D.P e).eval L.u ≠ 0) :=
    factor_growth (L.ok.w_order e).injective (L.ok.deg e) (L.ok.w_zero e) hx hy
  have ht (e : Bool) (hx : (L.D.A e true).eval L.a ≠ 0) (hy : (L.D.A e true).eval L.u ≠ 0) :=
    factor_growth (L.ok.z_order e true).injective (L.ok.edge e true) (L.ok.root e true) hx hy
  have h := L.switch
  rw [X,C,F₁,H₁,hh false (L.left.sign false).ne (L.early.sign false).ne,
    hh true (L.left.sign true).ne (L.early.sign true).ne,
    ht false (L.left.ne L.ok false true (by decide)) (L.early.ne L.ok false true (by decide)),
    ht true L.H₁p.ne' (L.early.ne L.ok true true (by decide))] at h
  simp only [Fin.sum_univ_four] at h
  exact h

theorem cheapU :
    L.stepU L.s + L.stepU L.π + 2 * L.stepU L.h + L.stepU L.η + Real.log (L.H.eval L.a) <
    L.stepU L.c + L.stepU L.d + 2 * L.stepU L.Z + L.stepU L.ξ + L.stepU L.A +
      Real.log (L.H₁.eval L.a) := by
  have cap (x : ℝ) (hx : L.u < x) (hz : x ≤ L.Z) : L.stepU x ≤ L.stepU L.Z := by
    rcases hz.eq_or_lt with rfl|h
    · exact le_rfl
    exact (step_right L.au hx h).le
  have hw := L.uN.trans L.NW
  linarith only [L.balanceU,cap _ (L.uh.trans (L.hj.trans (L.jl.trans L.lz))) (le_max_left _ _),
    cap _ hw (L.Wo.le.trans (le_max_right _ _)),step_right L.au L.uh L.hγ,
    step_right L.au (L.uh.trans L.hj) L.jl,step_right L.au L.uN L.Nδ,
    step_left L.au L.rp L.ra,step_middle L.aρ L.ρη L.ηu]

end Fan

end
end SPR.N9.Bend

