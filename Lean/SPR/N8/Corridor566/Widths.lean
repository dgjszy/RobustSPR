import SPR.N8.Corridor566.Scene

/-!
# Coefficient and differential bounds for the ordinary widths
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Cubic

variable {f : ℝ → ℝ} (h : Cubic f)
include h

theorem mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : f x ≤ f y := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := h.repr
  rw [e, e]
  gcongr

theorem slope {t : ℝ} (ht : 0 ≤ t) :
    ∃ u, HasDerivAt f u t ∧ 0 ≤ u ∧ t*u ≤ 3*(f t-f 0) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := h.repr
  have h₁ := hasDerivAt_id' t
  refine ⟨b+2*c*t+3*d*t^2, ?_, by positivity, ?_⟩
  · rw [funext e]
    convert ((((h₁.const_mul b).const_add a).add ((h₁.pow 2).const_mul c)).add
      ((h₁.pow 3).const_mul d)) using 1
    ring
  · rw [e, e]
    linarith only [mul_nonneg hb ht, mul_nonneg hc (sq_nonneg t)]

end Cubic

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)
include V

/-- The true odd endpoints after translation still have ordered
cubic and linear coefficients. -/
theorem oddCoefficients :
    D.G ≤ D.g ∧
    D.G*(D.ξ*D.A+D.B*(D.ξ+D.A)) ≤ D.g*(D.k*D.n+D.η*(D.k+D.n)) := by
  obtain ⟨a,b,c,d,_,hb,_,hd,e⟩ := V.odd.repr
  have h₁ := e 1
  have h₂ := e (-1)
  have h₃ := e 2
  have h₄ := e (-2)
  unfold Scene.gap Scene.H Scene.h₀ at h₁ h₂ h₃ h₄
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hb,hd]

end Scene.Valid

end
end SPR.N8.Corridor566
