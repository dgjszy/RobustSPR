import SPR.N9.RatioCost.Switch

/-!
# Pair the late factors without optimizing the odd amplitude
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem balanceV :
    L.stepV L.r + L.stepV L.s + L.stepV L.h + L.stepV L.l +
      changeLog (L.F₁.eval L.a) (L.F.eval L.v) + Real.log (L.H.eval L.a) =
    L.stepV 0 + (L.stepV L.c + L.stepV L.d + L.stepV L.j + L.stepV L.z) +
      (L.stepV L.ξ + L.stepV L.A + L.stepV L.N + L.stepV L.W₄) + Real.log (L.H₁.eval L.a) := by
  have hh (e : Bool) (hx : (L.D.P e).eval L.a ≠ 0) (hy : (L.D.P e).eval L.v ≠ 0) :=
    factor_growth (L.ok.w_order e).injective (L.ok.deg e) (L.ok.w_zero e) hx hy
  have ht (e : Bool) (hx : (L.D.A e true).eval L.a ≠ 0) (hy : (L.D.A e true).eval L.v ≠ 0) :=
    factor_growth (L.ok.z_order e true).injective (L.ok.edge e true) (L.ok.root e true) hx hy
  have h := L.switchV
  rw [X,C,H₁,hh false (L.left.sign false).ne (L.late.sign false).ne,
    hh true (L.left.sign true).ne (L.late.sign true).ne,
    ht true L.H₁p.ne' (L.late.ne L.ok true true (by decide))] at h
  simp only [Fin.sum_univ_four] at h
  exact h

theorem cheapV :
    L.stepV L.r + L.stepV L.s + L.stepV L.h + L.stepV L.B +
      Real.log L.due + Real.log (L.H.eval L.a) <
    L.stepV 0 + L.stepV L.c + L.stepV L.d + 2 * L.stepV L.Z +
      L.stepV L.ξ + L.stepV L.A + Real.log (L.H₁.eval L.a) + Real.log L.bill.m := by
  have cap (x : ℝ) (hx : L.v < x) (hz : x ≤ L.Z) : L.stepV x ≤ L.stepV L.Z := by
    rcases hz.eq_or_lt with rfl|h
    · exact le_rfl
    exact (step_right L.av hx h).le
  have hw := L.vN.trans L.NW
  linarith only [L.balanceV,L.log_bill,
    cap _ (L.vh.trans (L.hj.trans (L.jl.trans L.lz))) (le_max_left _ _),
    cap _ hw (L.Wo.le.trans (le_max_right _ _)),step_right L.av L.vB L.Bk,
    step_right L.av (L.vh.trans L.hj) L.jl,step_right L.av L.vN L.Nn]

end
end SPR.N9.Bend.Fan
