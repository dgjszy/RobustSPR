import SPR.N9.Cross.Upper

/-!
# Reversing a saturated corner at its negative real root
-/

namespace SPR.N9.Cross

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

private theorem reflected {P : ℝ[X]} (hd : P.natDegree ≤ 4)
    {x : ℝ} (hx : x ≠ 0) : (P.reflect 4).eval x⁻¹ = x⁻¹ ^ 4 * P.eval x := by
  letI : Invertible x := invertibleOfNonzero hx
  have he : (P.reflect 4).eval x⁻¹ * x ^ 4 = P.eval x := by
    simpa only [invOf_eq_inv, eval₂_id] using eval₂_reflect_mul_pow (RingHom.id ℝ) x 4 P hd
  rw [← he, ← mul_assoc, mul_comm _ ((P.reflect 4).eval x⁻¹), mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hx, one_pow, mul_one]

theorem reverse_at {z : ℝ} (hz : z ≠ 0) :
    L.flip.K.eval z⁻¹ = z⁻¹ ^ 9 * L.K.eval z := by
  change (L.D.flip.Q true true).eval z⁻¹ = z⁻¹ ^ 9 * (L.D.Q true true).eval z
  simp only [Data.flip,Data.Q,Bool.not_false,Bool.not_true,eval_add,eval_mul,eval_X,
    reflected (L.ok.deg _) hz,reflected (L.ok.edge _ _) hz]
  field_simp
  ring

theorem identify {g z : ℝ} (h : L.Pole g) (hz : z < 0) (he : L.K.eval z = 0) :
    g = -z := by
  have hn {u : ℝ} (hu : 0 < u) := sub_ne_zero.mpr (hz.trans hu).ne
  rw [h.identity,eval_mul,eval_pow,eval_mul,eval_C,eval_add,eval_C,eval_X] at he
  have hp : (Relay.quad L.a L.b L.m L.p).eval z ≠ 0 := by
    simp only [Relay.quad,eval_mul,eval_sub,eval_X,eval_C]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn L.low.pos) (hn L.high.pos))
      (hn L.late.pos)) (hn L.late₂.pos)
  have ht := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (pow_ne_zero _ hp))).resolve_left h.lead.ne'
  linarith only [ht]

theorem inverse {g : ℝ} (h : L.Pole g) : L.flip.Pole g⁻¹ := by
  obtain ⟨w,hw⟩ := L.flip.k_form
  have hn := neg_neg_of_pos h.pos
  have he : L.K.eval (-g) = 0 := by rw [h.identity]; simp
  have hs : w = -(-g)⁻¹ := L.flip.identify hw
    (by rw [inv_neg]; exact neg_neg_of_pos (inv_pos.mpr h.pos))
    (by rw [L.reverse_at hn.ne,he,mul_zero])
  rw [inv_neg,neg_neg] at hs
  exact hs ▸ hw
end Frame

end
end SPR.N9.Cross

