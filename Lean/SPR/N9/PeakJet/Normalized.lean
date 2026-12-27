import SPR.N9.PeakJet.Factors

/-!
# An order-free induction in place of the expansion over pairs
-/
namespace SPR.N9.PeakJet
noncomputable section

open PeakCone SPR.N8.TailPeak

/-- Strict excess curvature is preserved, even when an increment is zero. -/
def Strong (P : Params) (f : ℝ → ℝ) (a u : ℝ) :=
  State P f a u ∧ P.a^2 < u

theorem Strong.step {P : Params} {f : ℝ → ℝ} {a u d c : ℝ} (h : Strong P f a u)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hl : c ≤ P.a) :
    Strong P (fun x => f x*(1+d*x/(1+c*x))) (a+d) (u+d*(a-c)) :=
  ⟨h.1.step hd hc hl,lt_add_of_lt_of_nonneg h.2 (mul_nonneg hd
    (by linarith [P.ap,h.1.slope]))⟩

namespace Factors
variable (F : Factors)

set_option maxHeartbeats 1400000 in
theorem main : Strong F.toParams F.path F.rate F.curve := by
  have hd : 0 < 2*(F.α-1) := by linarith [F.α1]
  have hq : Strong F.toParams F.seed (2*F.a+2*(F.α-1))
      (F.a^2+2*(F.α-1)*(2*F.a-1)+(F.β-2*F.α+1)) :=
    ⟨State.quad F.toParams hd F.q0,
      lt_add_of_lt_of_nonneg (lt_add_of_pos_right _
        (mul_pos hd (by linarith [F.a1]))) F.q0⟩
  have hj := (hq.step (sub_nonneg.mpr F.J1.le) zero_le_one F.a1.le).step
    (sub_nonneg.mpr F.J1.le) zero_le_one F.a1.le
  have hb := (hj.step (sub_nonneg.mpr F.IB.le) F.Ip.le (F.IB.trans F.BA).le).step
    (sub_nonneg.mpr (F.CI.trans F.IB).le) F.Cp.le F.CA.le
  convert! hb.step F.νp le_rfl F.ap.le using 1 <;>
    simp only [curve,rate,first,second] <;> ring

theorem curve_pos : F.a^2 < F.curve := F.main.2

theorem bound {x b : ℝ} (hp : 0 < x) (hx : x*b < F.a) (hu : F.curve ≤ F.a^2+b) :
    F.val x ≤ 1+F.rate*x+x^2*(F.a^2+F.multiplier b x*(F.curve-F.a^2)) :=
  (F.path_eq hp).symm.le.trans (F.main.1.future x b hp hx hu)
end Factors
end
end SPR.N9.PeakJet
