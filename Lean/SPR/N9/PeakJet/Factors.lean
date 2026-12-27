import SPR.N9.PeakJet.Product

/-!
# The actual factors of the normalized lower spectrum
-/
namespace SPR.N9.PeakJet
noncomputable section

open PeakCone SPR.N8.TailPeak

/-- Reciprocal distances at the same peak. The quadratic is normalized to
1 + 2 α u + β u². The remaining linear factor contributes ν. -/
structure Factors extends Params where
  B : ℝ
  I : ℝ
  C : ℝ
  J : ℝ
  ν : ℝ
  α : ℝ
  β : ℝ
  J1 : 1 < J
  JC : J < C
  CI : C < I
  IB : I < B
  BA : B < a
  νp : 0 ≤ ν
  α1 : 1 < α
  q0 : 0 ≤ β-2*α+1

namespace Factors
variable (F : Factors)

def val (x : ℝ) :=
  (1+F.a*x)^2*(1+F.ν*x)*(1+F.B*x)^2*(1+F.J*x)^2*(1+2*F.α*x+F.β*x^2) /
    ((1+F.C*x)*(1+F.I*x)*(1+x)^4)
def first := 4 + F.C + F.I
def second := 4 + F.C^2 + F.I^2
def rate := 2*(F.a+F.B+F.J+F.α)+F.ν-F.first
def curve := (F.rate^2-2*(F.a^2+F.B^2+F.J^2+2*F.α^2-F.β)-F.ν^2+F.second)/2

theorem Cp : 0 < F.C := zero_lt_one.trans (F.J1.trans F.JC)
theorem Ip : 0 < F.I := F.Cp.trans F.CI
theorem CA : F.C < F.a := F.CI.trans (F.IB.trans F.BA)
theorem rate_pos : 2*F.a < F.rate := by
  unfold rate first
  linarith [F.J1,F.α1,F.CI,F.IB,F.νp]

def seed (x : ℝ) := (1+F.a*x)^2*
  (1+2*(F.α-1)*x/(1+x)+(F.β-2*F.α+1)*x^2/(1+x)^2)
def path (x : ℝ) :=
  F.seed x*(1+(F.J-1)*x/(1+1*x))*(1+(F.J-1)*x/(1+1*x))*
    (1+(F.B-F.I)*x/(1+F.I*x))*(1+(F.B-F.C)*x/(1+F.C*x))*(1+F.ν*x/(1+0*x))

theorem path_eq {x : ℝ} (hx : 0 < x) : F.path x = F.val x := by
  have hi := F.Ip
  have hc := F.Cp
  have hj : 1+(F.J-1)*x/(1+1*x) = (1+F.J*x)/(1+x) := by
    rw [one_mul]; field_simp; ring
  have hb (y : ℝ) (hy : 0 < y) :
      1+(F.B-y)*x/(1+y*x) = (1+F.B*x)/(1+y*x) := by field_simp; ring
  have hq : F.seed x = (1+F.a*x)^2*(1+2*F.α*x+F.β*x^2)/(1+x)^2 := by
    unfold seed
    field_simp
    ring
  rw [path,hq,hj,hb _ hi,hb _ hc,zero_mul,add_zero,div_one,val]
  field_simp

end Factors
end
end SPR.N9.PeakJet
