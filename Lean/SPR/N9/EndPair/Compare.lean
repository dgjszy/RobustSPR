import SPR.N9.EndPair.Growth

/-!
# The two upper contacts at one gain force a strict spacing restriction
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

def partA (x : ℝ) :=
  C.hi*C.κ*(x-C.r)*(x-C.s)*(x-C.h)*(x-C.ρ)*(x-C.π)*(C.l-x)

def partB (x : ℝ) :=
  C.lo*C.θ*(x-C.c)*(x-C.d)*(x-C.j)*(x-C.ξ)*(x-C.K)*(C.z-x)

theorem parts : Growth (C.partA C.p) (C.partA C.q) (C.partB C.p) (C.partB C.q) := by
  have h₀ := Growth.scale (mul_pos C.hip C.κp) (mul_pos C.lop C.θp)
  have h₁ := Growth.up (C.wm 1 2 (by decide) (by decide) (by decide)).le
    (C.cπ.trans (C.πK.trans C.Kp)) C.pq
  have h₂ := Growth.up (C.wm 3 4 (by decide) (by decide) (by decide)).le
    (C.dg.trans (C.gB.trans (C.BY.trans (C.Yγ.trans C.γp)))) C.pq
  have h₃ := Growth.up (C.wm 5 6 (by decide) (by decide) (by decide)).le C.jp C.pq
  have h₄ := Growth.up (C.ρη.trans C.ηξ).le (C.ξK.trans C.Kp) C.pq
  have h₅ := Growth.up C.πK.le C.Kp C.pq
  exact (((((h₀.mul h₁).mul h₂).mul h₃).mul h₄).mul h₅).mul
    (Growth.far C.lz.le C.ql C.pq)

theorem pin_value (x : ℝ) (h : (C.sheet true true).eval x = 0) :
    C.partA x * ((x-C.γ)*(x-C.δ)) = C.partB x * (x*(x-C.N)*(C.W-x)) := by
  rw [C.corner,eval_add,eval_mul,eval_mul,Xw,Vw,eval_mul,eval_X,F,H,C.weak_eval,
    C.weak_eval,C.edge_eval false true (Or.inl rfl),C.edge_eval true true (Or.inr rfl)] at h
  change C.hi*((x-C.r)*(x-C.s)*(x-C.h)*(x-C.l)) *
      (C.κ*((x-C.ρ)*(x-C.π)*(x-C.γ)*(x-C.δ))) +
    x*(C.lo*((x-C.c)*(x-C.d)*(x-C.j)*(x-C.z))) *
      (C.θ*((x-C.ξ)*(x-C.K)*(x-C.N)*(x-C.W))) = 0 at h
  unfold partA partB
  linear_combination -h

theorem relative :
    C.q*(C.q-C.N)*(C.W-C.q) * ((C.p-C.γ)*(C.δ-C.p)) ≤
      C.p*(C.N-C.p)*(C.W-C.p) * ((C.q-C.γ)*(C.q-C.δ)) := by
  apply C.parts.extract
    (mul_pos (mul_pos C.pp (sub_pos.mpr C.pN)) (sub_pos.mpr (C.pq.trans C.qW)))
    (mul_pos (mul_pos C.posq (sub_pos.mpr (C.Nδ.trans C.δq))) (sub_pos.mpr C.qW))
  · rw [← neg_sub C.p C.δ,← neg_sub C.p C.N]
    linear_combination -C.pin_value C.p (C.pin false)
  exact C.pin_value C.q (C.pin true)

end Chart

end
end SPR.N9.EndPair
