import SPR.N9.LongPair.Build
import SPR.N9.LongPair.FarPair

/-!
# Thirteen earlier factors and one right-hand ratio
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

open Terminal

theorem allocate (j : Fin 13) (x : ℝ)
    (h : x ≤ C.lowEnd j.castSucc.castSucc.castSucc) :
    Paired (C.S x) (C.S (C.earlyRoots j)) :=
  Paired.compare C.span (h.trans (C.lower _).le) (C.early j)

def head := C.S C.r*C.S C.s*C.S C.h*C.newCore

theorem Qeq : C.pack.Q = C.S C.Y * C.S C.π * (C.S C.K^3*C.S C.α*C.span.X) := by
  change C.S C.Y * C.S C.π * (C.S C.K^3*C.S C.α*C.span.X^(0+1)) = _
  rw [zero_add,pow_one]

theorem pairing : Paired (C.head*C.pack.Q) (jet C.span C.prior) := by
  have h := (C.allocate 0 C.α (le_rfl)).mul (
    (C.allocate 1 0 ((C.origin.trans C.gate.left).le)).mul (
    (C.allocate 2 C.r ((C.gate.ra).le)).mul (
    (C.allocate 3 C.start ((C.gate.re).le)).mul (
    (C.allocate 4 C.π (le_rfl)).mul (
    (C.allocate 5 C.π ((C.πu).le)).mul (
    (C.allocate 6 C.s ((C.sv).le)).mul (
    (C.allocate 7 C.K (le_rfl)).mul (
    (C.allocate 8 C.K ((C.Kf).le)).mul (
    (C.allocate 9 C.K ((C.Kf.trans (C.fd.trans C.dg)).le)).mul (
    (C.allocate 10 C.Y (le_rfl)).mul (
    (C.allocate 11 C.h ((C.hL).le)).mul (
    (C.allocate 12 C.γ ((C.γL.trans C.Lw).le))))))))))))))
  have hz : C.S 0 = C.span.X := by simp [S,Span.shift]
  rw [hz] at h
  rw [C.prior_eq,C.Qeq]
  convert h using 1
  unfold head newCore
  ring

theorem complete : Paired (C.head*C.pack.Q*(-C.S C.l)) (jet C.span C.prior*(-C.S C.remote)) :=
  C.pairing.mul (far_pair C.span C.ql (C.lz.trans (C.ze.trans C.eremote)))

end Chart

end
end SPR.N9.LongPair
