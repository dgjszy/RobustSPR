import SPR.N8.Corridor566.Distances
import SPR.N8.Corridor566.Widths

/-!
# Two evaluations of the same increasing even width
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

include V

omit V in
theorem base (D : Scene) : 0 < D.F 0 ∧ D.F 0 < D.E 0 := by
  have hp := D.ap.trans D.aρ
  have hf := zero_lt_one.trans D.wπ'
  have hg := D.xp.trans D.xγ
  have hh := D.xp.trans D.xδ
  have ha := D.αp
  have hi := D.ip
  have hy := D.xp.trans D.xY
  have ho := D.xp.trans D.xO
  have hn : D.f 0 < 0 := by
    simp only [f, add_zero, sub_zero]
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hi) hy) ho
  constructor
  · simp only [F, sub_zero]
    positivity
  · rw [E]
    linarith only [hn]

theorem sheet {t : ℝ} (hi : D.i ≤ t) (hx : t ≤ D.x) :
    0 < D.E t ∧ D.E t ≤ D.F t ∧ D.F 0 < D.F t := by
  have ht := D.ip.trans_le hi
  have h₁ : 0 ≤ D.f t := mul_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (add_pos D.αp ht).le) (sub_nonpos.mpr hi))
    (sub_pos.mpr (hx.trans_lt D.xY)).le) (sub_pos.mpr (hx.trans_lt D.xO)).le
  have h₂ : D.E t ≤ D.F t := sub_le_self _ h₁
  have h₃ := (base D).2.trans_le (V.even.mono le_rfl ht.le)
  exact ⟨(base D).1.trans h₃, h₂, h₃.trans_le h₂⟩

theorem constant {t : ℝ} (hi : D.i ≤ t) (hx : t ≤ D.x) :
    D.a / (t-D.a) * (1/(t-1)) * (D.n/(D.n-t)) * (D.δ/(D.δ-t)) < D.E 0 / D.E t := by
  have hp := D.ip.trans_le hi
  have hw := D.wi.trans_le hi
  have hr := D.aρ.trans (D.ρη.trans (D.ηw.trans hw))
  have hf := D.πi.trans_le hi
  have hg := hx.trans_lt D.xγ
  have hn := hx.trans_lt D.xn
  have hd := hx.trans_lt D.xδ
  have h₁ : D.a / (t-D.a) < D.ρ / (t-D.ρ) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hr) (sub_pos.mpr (D.ρη.trans (D.ηw.trans hw)))]
    linarith only [mul_pos (sub_pos.mpr D.aρ) hp]
  have h₂ : 1/(t-1) < D.π/(t-D.π) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hw) (sub_pos.mpr hf)]
    linarith only [mul_pos (sub_pos.mpr D.wπ') hp]
  have h₃ : D.n/(D.n-t) < D.γ/(D.γ-t) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hn) (sub_pos.mpr hg)]
    linarith only [mul_pos (sub_pos.mpr D.γn) hp]
  have he := V.sheet hi hx
  have ha := sub_pos.mpr hr
  have hb := sub_pos.mpr hw
  have hc := sub_pos.mpr hn
  have hδ := sub_pos.mpr hd
  have ap := D.ap
  have np := D.np
  have dp := hp.trans hd
  refine lt_trans (b := D.F 0 / D.F t) ?_ ?_
  swap
  · exact (div_le_div_of_nonneg_left (base D).1.le he.1 he.2.1).trans_lt
      ((div_lt_div_iff_of_pos_right he.1).mpr (base D).2)
  rw [show D.F 0 / D.F t =
      D.ρ/(t-D.ρ) * (D.π/(t-D.π)) * (D.γ/(D.γ-t)) * (D.δ/(D.δ-t)) by
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    unfold F
    congr 1 <;> ring]
  have h₄ := (show 0 < 1/(t-1) by positivity).trans h₂
  have h₅ := (show 0 < D.n/(D.n-t) by positivity).trans h₃
  have h₆ := (show 0 < D.a/(t-D.a) by positivity).trans h₁
  gcongr

end Scene.Valid

end
end SPR.N8.Corridor566
