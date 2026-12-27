import SPR.N9.Terminal.Build
import SPR.N9.Terminal.Paired

/-!
# Pair fourteen positive factors in their actual order
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth Frame

theorem allocate (j : Fin 14) (x : ℝ) (h : x ≤ C.lowEnd j.castSucc.castSucc) :
    Paired (C.S x) (C.S (C.earlyRoots j)) :=
  Paired.compare C.B (h.trans (C.lower _).le) (C.early j)

def head := C.S C.r*C.S C.s*C.S C.h*C.evenCore

theorem Qeq : C.pack.Q = C.S C.Y * C.S C.π * (C.S C.K^3*C.S C.α*C.B.X^2) := rfl

theorem pairing : Paired (C.head*C.pack.Q) (jet C.B C.prior) := by
  have h := (C.allocate 0 0 (le_rfl)).mul (
    (C.allocate 1 C.α (le_rfl)).mul (
    (C.allocate 2 0 ((C.origin.trans (C.ωα.trans C.gate.left)).le)).mul (
    (C.allocate 3 (min C.r C.ρ) (C.gate.ra.le)).mul (
    (C.allocate 4 (max C.r C.ρ) (C.gate.re.le)).mul (
    (C.allocate 5 C.π (le_rfl)).mul (
    (C.allocate 6 C.π (C.πb.le)).mul (
    (C.allocate 7 C.s (C.below.le)).mul (
    (C.allocate 8 C.K (le_rfl)).mul (
    (C.allocate 9 C.K (C.Kv.le)).mul (
    (C.allocate 10 C.K ((C.Kv.trans (C.vd.trans C.dx)).le)).mul (
    (C.allocate 11 C.Y (le_rfl)).mul (
    (C.allocate 12 C.γ (le_rfl)).mul (
    (C.allocate 13 C.h ((C.hn.trans C.ny).le)))))))))))))))
  have hz : C.S 0 = C.B.X := by simp [S,Span.shift]
  rw [hz] at h
  rw [C.prior_eq,C.Qeq]
  convert h using 1
  unfold head evenCore
  rcases le_total C.r C.ρ with hr|hr
  · rw [min_eq_left hr,max_eq_right hr]
    ring
  · rw [min_eq_right hr,max_eq_left hr]
    ring

end Chart

end
end SPR.N9.Terminal
