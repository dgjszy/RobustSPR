import SPR.N9.FreeAnchor.Line

/-!
# At the fourth row the exact pair remainder factors into two decreasing terms

This uses neither c < ξ nor its reverse. The product also works when
the two poles coincide.
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

def earlyRate := (V.c - V.r) * (V.s - V.c) / (-V.c)
def dropTerm (t : ℝ) :=
  (t - V.α) / (t - V.ξ) * ((1 - V.U 0) + V.earlyRate / (t - V.c))

theorem cs0 (hs : V.s < 0) : V.c < 0 := V.cs.trans hs
theorem dist0 (hs : V.s < 0) : V.ξ < 0 := V.ξs.trans hs
theorem early_pos (hs : V.s < 0) : 0 < V.earlyRate :=
  div_pos (mul_pos (sub_pos.mpr V.rc) (sub_pos.mpr V.cs)) (neg_pos.mpr (V.cs0 hs))
theorem pair_pos (hs : V.s < 0) : 0 < V.U 0 :=
  div_pos (mul_pos (sub_pos.mpr (V.rc.trans (V.cs0 hs))) (sub_pos.mpr hs))
    (mul_pos (sub_pos.mpr (V.cs0 hs)) (sub_pos.mpr (V.dist0 hs)))

theorem drop_eq (hs : V.s < 0) {t : ℝ} (ht : 0 < t) :
    V.curve t = V.U 0 * (-V.α) + t * (V.U 0 + V.dropTerm t) := by
  have hc := (V.cs0 hs).ne
  have hi := (V.dist0 hs).ne
  have he := sub_pos.mpr ((V.cs0 hs).trans ht)
  have hf := sub_pos.mpr ((V.dist0 hs).trans ht)
  unfold curve dropTerm earlyRate U
  simp only [zero_sub]
  field_simp
  ring

theorem drop_term (hs : V.s < 0) (he : V.U 0 ≤ 1) {t : ℝ}
    (ht : 0 < t) (hq : t ≤ V.q) :
    0 < V.dropTerm V.q ∧ V.dropTerm V.q ≤ V.dropTerm t := by
  have hi := sub_pos.mpr ((V.dist0 hs).trans ht)
  have hi' := sub_pos.mpr ((V.dist0 hs).trans V.qp)
  have ha := sub_pos.mpr (V.α0.trans V.qp)
  have hc := sub_pos.mpr ((V.cs0 hs).trans ht)
  have hc' := sub_pos.mpr ((V.cs0 hs).trans V.qp)
  have hm : (V.q - V.α) / (V.q - V.ξ) ≤ (t - V.α) / (t - V.ξ) := by
    rw [div_le_div_iff₀ hi' hi]
    linarith only [mul_nonneg (sub_nonneg.mpr (V.αr.trans V.rξ).le) (sub_nonneg.mpr hq)]
  have hd := div_le_div_of_nonneg_left (V.early_pos hs).le hc (sub_le_sub_right hq V.c)
  have hx := add_pos_of_nonneg_of_pos (sub_nonneg.mpr he) (div_pos (V.early_pos hs) hc')
  exact ⟨mul_pos (div_pos ha hi') hx,mul_le_mul hm (add_le_add le_rfl hd)
    hx.le ((div_pos ha hi').le.trans hm)⟩

theorem low_test (hu : V.u = 0) (he : V.U 0 ≤ 1) : V.Low := by
  have hs := V.su.trans_eq hu
  have ht := (V.drop_term hs he V.qp le_rfl).1
  apply V.line_low _ (V.drop_eq hs V.qp) _ (V.early_gain hu).le
  · linarith only [mul_pos V.τp ht,mul_pos V.τa (V.pair_pos hs)]
  · intro t hm
    obtain ⟨hp,hq,_⟩ := V.positive_early hm
    rw [V.drop_eq hs hp]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (V.drop_term hs he hp hq.le).2) hp.le)

end SPR.N9.FreeRate.View
end
