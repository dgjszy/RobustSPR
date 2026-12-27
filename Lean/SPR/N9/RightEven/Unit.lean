import SPR.N9.RightEven.Export

/-!
# The same three poles in the slope and the secant
-/
namespace SPR.N9.RightEven
noncomputable section

open SecPair TwinFee
namespace Frame

variable (P : Frame)

def core := P.X⁻¹ * (P.shift P.m)⁻¹

def k₀ := 1 / P.q + 1 / (P.q - P.m)
def k₁ := P.k₀ + 1 / P.V

def j₀ := 1 / P.p + P.q / P.p * (1 / (P.p - P.m))
def j₁ := P.j₀ + (1 + P.gap * P.j₀) * (1 / (P.p - P.i))

def fee (k j : ℝ) :=
  toll (P.N - P.p) P.B (1 / P.U + k)
    (1 / (P.p - P.Y) + P.U / (P.p - P.Y) * j) P.gap

theorem base : Quote P.toSpan P.core P.k₀ P.j₀ := by
  simpa [Span.shift,core,k₀,j₀] using
    (Quote.pole (P := P.toSpan) P.mp).under P.pp

theorem more : Quote P.toSpan (P.core * (P.shift P.i)⁻¹) P.k₁ P.j₁ :=
  P.base.mul (Quote.pole P.ip)

theorem unit {G : Jet} {k j : ℝ} (h : Quote P.toSpan G k j) :
    P.dd true (P.shift P.N * (((P.shift P.Y)⁻¹ * G) * (-P.shift P.W))) ≤
    -P.fee k j * (P.U⁻¹ * val G true) := by
  have h₀ := h.under P.Yp
  have h₁ := tangent P.toSpan h₀.price h₀.sec P.pN.le P.Nq.le P.qW
  rw [val_mul,val_inv,Span.val_shift,Span.high] at h₁
  exact h₁

end Frame

end
end SPR.N9.RightEven
