import SPR.N9.FreeDomain.End

/-!
# Use finite readings of the affine gain, without differentiating or separating c and ξ
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

def curve (t : ℝ) := V.U t * (t - V.α)
def graph (t : ℝ) := V.baseGain * V.curve t - V.G * (t + V.τ)

theorem rξ : V.r < V.ξ := V.rρ.trans (V.ρη.trans V.ηξ)

theorem τa : 0 < V.τ + V.α := by
  change 0 < V.unit * V.w + V.unit * (V.C.α - V.w)
  linarith only [mul_pos V.up (V.C.origin.trans V.C.ωα)]

theorem graph_eq {t : ℝ} (ht : 0 ≤ t) :
    V.graph t = V.G * ((t + V.τ) * (V.χ t - 1)) := by
  have hg : 0 < V.G := V.gain_pos _
  have hp := add_pos_of_nonneg_of_pos ht V.τp
  unfold graph curve χ
  field_simp

theorem positive_early {t : ℝ} (ht : t ∈ [V.v,1,V.y,V.p]) : 0 < t ∧ t < V.q ∧ V.s < t := by
  have hq := V.oneY.trans (V.yp.trans V.pq)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨V.vp,V.v1.trans hq,V.sv⟩
  · exact ⟨one_pos,hq,V.s1⟩
  · exact ⟨V.y_pos,V.yp.trans V.pq,V.s1.trans V.oneY⟩
  · exact ⟨V.pp,V.pq,V.s1.trans (V.oneY.trans V.yp)⟩

theorem low_of_graph (hq : 0 ≤ V.graph V.q)
    (hd : ∀ t ∈ [V.v,1,V.y,V.p], V.graph V.q * t ≤ V.graph t * V.q) : V.Low := by
  have hg : 0 < V.G := V.gain_pos _
  rw [V.graph_eq V.qp.le] at hq
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_right hq hg) (add_pos V.qp V.τp))
  intro t ht
  specialize hd t ht
  rw [V.graph_eq V.qp.le,V.graph_eq (V.positive_early ht).1.le,
    mul_assoc V.G,mul_assoc V.G] at hd
  exact le_of_mul_le_mul_left hd hg

theorem affine_low {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : V.graph V.q = a + V.q * b)
    (ht : ∀ t ∈ [V.v,1,V.y,V.p], a + t * b ≤ V.graph t) : V.Low := by
  apply V.low_of_graph (hq.symm ▸ add_nonneg ha (mul_nonneg V.qp.le hb))
  intro t h
  rw [hq]
  linarith only [mul_nonneg ha (sub_nonneg.mpr (V.positive_early h).2.1.le),
    mul_le_mul_of_nonneg_right (ht t h) V.qp.le]

end SPR.N9.FreeRate.View
end
