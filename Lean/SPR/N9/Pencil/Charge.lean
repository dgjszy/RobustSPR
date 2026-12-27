import SPR.N9.Pencil.Even
import SPR.N9.Pencil.Odd

/-!
# A common price for both signs of the residual
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}

namespace Node
variable (n : Node M)

theorem charge {q C D R g f ε : ℝ} (hu : n.x < 1) (hl : q ≤ n.Q)
    (hc : 0 < C) (hd : 0 < D) (hg : 0 ≤ g) (hf : g * (1 - n.x) ≤ f)
    (he : 0 < ε) (hz : n.Q * n.x * C * f * ε = R * D) :
    q * (n.x * (1 - n.x) * g * ε / D) * C ≤ R := by
  have hv : q * (g * (1 - n.x)) ≤ n.Q * f :=
    mul_le_mul hl hf (mul_nonneg hg (sub_nonneg.mpr hu.le)) n.qp.le
  have hh := mul_le_mul_of_nonneg_right hv (mul_pos (mul_pos n.xp hc) he).le
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hd,← hz]
  linarith only [hh]

theorem single {q C R g f : ℝ} (hu : n.x < 1) (hl : q ≤ n.Q)
    (hc : 0 < C) (hg : 0 ≤ g) (hf : g * (1 - n.x) ≤ f)
    (ha : (frame M).α < n.x) (hz : n.Q * n.x * C * f = R * ((n.x - (frame M).α) * (1 - n.x))) :
    q * (n.x * g / (n.x - (frame M).α)) * C ≤ R := by
  have hi := sub_pos.mpr hu
  have ht := n.charge hu hl hc (mul_pos (sub_pos.mpr ha) hi) hg hf one_pos
    ((mul_one _).trans hz)
  rw [mul_one,show n.x * (1 - n.x) * g = n.x * g * (1 - n.x) by ring,
    mul_div_mul_right _ _ hi.ne'] at ht
  exact ht

theorem low_fee (hx : n.x < (frame M).η) :
    ((frame M).η - n.x) * (1 - n.x) ≤ n.fee false := by
  have hn : (E M).n < n.T := lt_of_not_ge fun h ↦
    hx.not_ge (div_le_div_of_nonneg_left (H M).kp.le n.tp h)
  exact (mul_le_mul_of_nonneg_left n.Bγ.le (sub_nonneg.mpr hx.le)).trans (n.lower hn)

theorem high_fee (hx : (frame M).ξ < n.x) :
    (n.x - (frame M).ξ) * (1 - n.x) ≤ -n.fee true := by
  rw [n.upper,← neg_mul,neg_sub]
  exact mul_le_mul_of_nonneg_left n.Bγ.le (sub_nonneg.mpr hx.le)

end Node
end
end SPR.N9.Pencil


