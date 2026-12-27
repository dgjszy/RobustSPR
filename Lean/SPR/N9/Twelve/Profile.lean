import SPR.N9.Twelve.Frame

/-!
# The twelfth-degree comparison and its trace
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound
variable (D : Frame)

def tracePrice := 2*D.L.m+2*D.a+2*D.b+2*D.m+D.α+D.i+D.k+D.n-D.g

theorem traced : Traced D.comparison 12 1 D.tracePrice := by
  have f := Traced.pair D.L
  have fa := (((((f.root D.a).root D.a).root D.b).root D.b).root D.m).root D.m
  have h₁ := (((fa.root D.α).root D.i).root D.k).root D.n
  have g := Traced.line 0
  have ga := (((((g.root D.c).root D.d).root D.j).root D.η).root D.β).root D.ν
  have h₂ := (((ga.root D.ρ).root D.π).root D.γ).root D.δ
  have h := Traced.add (c := D.g) h₁ h₂
  convert h using 1
  · ext t
    simp only [comparison,P,low,high,odd,sub_zero,pow_two,mul_assoc,mul_comm,mul_left_comm]
  · unfold tracePrice
    ring

end
end SPR.N9.Twelve.Frame
