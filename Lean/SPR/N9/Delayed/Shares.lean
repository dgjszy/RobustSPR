import SPR.N9.Delayed.Double

/-!
# Two allocations of exactly the same ordered roots
-/
namespace SPR.N9.Delayed
noncomputable section

open SecPair PairWidth Terminal

theorem chain {A F G : Jet} (h : Paired A F) (k : Paired F G) : Paired A G := by
  obtain ⟨J,hj,ej⟩ := h.pay
  obtain ⟨B,hb,eb⟩ := k.pay
  exact ⟨k.nonzero,_,hj.mul hb,by rw [mul_assoc,eb,ej]⟩

namespace Chart
variable (C : Chart)

theorem allocate (j : Fin 14) (x : ℝ) (h : x ≤ C.lowEnd j.castSucc.castSucc) :
    Paired (C.S x) (C.S (C.earlyRoots j)) :=
  Paired.compare C.B (h.trans (C.lower _).le) (C.early j)

def head := C.S C.r*C.S C.s*C.S C.h*C.evenCore

theorem prior_pos (b : Bool) : 0 < val (jet C.B C.prior) b := by
  rw [C.prior_eq]
  repeat' first | apply mul_pos | exact C.B.away (C.early _) b

theorem ξ_pair : Paired (C.S C.ξ) (C.S (C.earlyRoots 5)*C.S (C.earlyRoots 6)) :=
  chain (two_poles C.B C.bw C.wξ C.distance)
    ((C.allocate 5 C.b le_rfl).mul (C.allocate 6 C.w le_rfl))

theorem forE : Paired (C.head*Reprice.coverE C.pack) (jet C.B C.prior) := by
  have h := (C.allocate 0 0 le_rfl).mul (
    (C.allocate 1 C.α le_rfl).mul (
    (C.allocate 2 C.α C.αz.le).mul (
    (C.allocate 3 C.r C.ra.le).mul (
    (C.allocate 4 C.ρ C.ρη.le).mul (
    C.ξ_pair.mul (
    (C.allocate 7 C.π le_rfl).mul (
    (C.allocate 8 C.K le_rfl).mul (
    (C.allocate 9 C.s (C.sK.trans C.Kv).le).mul (
    (C.allocate 10 C.i (C.iK.trans (C.Kv.trans (C.vd.trans C.dx))).le).mul (
    (C.allocate 11 C.Y le_rfl).mul (
    (C.allocate 12 C.h C.hn.le).mul (
    (C.allocate 13 C.γ (C.γn.trans C.ny).le)))))))))))))
  have hz : C.S 0 = C.B.X := by simp [S,Span.shift]
  rw [hz] at h
  rw [C.prior_eq]
  change Paired (C.head * (C.B.X*C.S C.ξ*C.S C.K*(C.S C.Y*C.S C.i*C.S C.α^2))) _
  convert h using 1
  · unfold head evenCore
    ring
  · ring

end Chart

end
end SPR.N9.Delayed
