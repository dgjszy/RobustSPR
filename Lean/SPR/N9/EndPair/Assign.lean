import SPR.N9.EndPair.Spaced
import SPR.N9.Terminal.Paired

/-!
# A single ordered denominator pays both normalized terms
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open SecPair PairWidth Terminal

theorem allocate (j : Fin 13) (x : ℝ) (h : x ≤ C.lowEnd j.castSucc.castSucc) :
    Paired (C.S x) (C.S (C.earlyRoots j)) :=
  Paired.compare C.span (h.trans (C.lower _).le) (C.early j)

theorem paired : Paired (C.S C.h * C.S C.m) (C.S C.g * C.S C.L) := by
  have gp : C.g < C.span.p := C.gB.trans (C.BY.trans (C.Yγ.trans C.γp))
  have lp : C.L < C.span.p := C.Lw.trans (C.wj.trans C.jp)
  refine ⟨fun i => mul_ne_zero (C.span.away gp i).ne' (C.span.away lp i).ne',
    _,C.joint,?_⟩
  calc
    _ = C.S C.h*C.S C.m * (C.S C.g*(C.S C.g)⁻¹) * (C.S C.L*(C.S C.L)⁻¹) := by ring
    _ = _ := by rw [C.span.inverse gp,C.span.inverse lp,mul_one,mul_one]

def common := C.S C.r*C.S C.s*C.S C.h*C.newCore*C.S C.K*C.S C.i*C.S C.Y*C.span.X

def assigned := C.common*C.S C.α*C.S C.π*C.S C.m

theorem paired_shift :
    Paired (C.S C.h*C.S C.m) (C.S (C.earlyRoots 9)*C.S (C.earlyRoots 11)) := by
  have he := (C.allocate 9 C.g le_rfl).mul (C.allocate 11 C.L le_rfl)
  obtain ⟨G,hg,hg'⟩ := he.pay
  obtain ⟨F,hf,hf'⟩ := C.paired.pay
  exact ⟨he.nonzero,_,hf.mul hg,by rw [mul_assoc,hg',hf']⟩

theorem assignment : Paired C.assigned (jet C.span C.prior) := by
  have h := (C.allocate 0 C.α le_rfl).mul (
    (C.allocate 1 0 (C.origin.trans C.αa).le).mul (
    (C.allocate 2 C.r C.rb.le).mul (
    (C.allocate 3 C.start C.ρgate.le).mul (
    (C.allocate 4 C.π le_rfl).mul (
    (C.allocate 5 C.π C.πu.le).mul (
    (C.allocate 6 C.s C.sv.le).mul (
    (C.allocate 7 C.K le_rfl).mul (
    (C.allocate 8 C.i (C.iK.trans C.Kf).le).mul (
    C.paired_shift.mul (
    (C.allocate 10 C.Y le_rfl).mul (
    (C.allocate 12 C.γ (C.γL.trans C.Lw).le))))))))))))
  have hz : C.S 0 = C.span.X := by simp [S,Span.shift]
  rw [hz] at h
  rw [C.prior_eq]
  convert h using 1
  · unfold assigned common newCore
    ring
  ring

end Chart

end
end SPR.N9.EndPair
