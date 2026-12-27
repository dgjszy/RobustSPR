import SPR.N9.Ratio115.Window

/-!
# An absolute price for the prefix of the terminal two-pole bound
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Budget115 Ratio115
variable {D : Frame} (F : D.Fifth)

theorem shifted {p : ℝ} (hn : D.ν < D.m) (hj : D.j < p) :
    0 < D.pool p F.v ∧ D.pool p F.v ≤ D.pool p D.τ := by
  have h₁ := Bill.past F.tv D.αp D.ατ
  have h₂ := Bill.down F.tv (F.vx.trans D.xγ) (D.γν.trans hn)
  have h₃ := Bill.down F.tv (F.vx.trans D.xν') hn
  have h₄ := Bill.down F.tv (F.vx.trans (D.xν'.trans D.νδ)) D.δn
  have h₅ := Bill.down F.tv F.vj hj
  have h := (((h₁.mul h₂).mul h₃).mul h₄).mul h₅
  exact ⟨h.last,le_trans (le_mul_of_one_le_left h.last.le (le_add_of_nonneg_right
    (mul_nonneg (sub_pos.mpr F.tv).le h.amount))) h.compare⟩

theorem floor_fee {p : ℝ} (hn : D.ν < D.m) (hj : D.j < p) :
    D.window*D.latePenalty < D.denomCost p D.τ / F.upperPool p := by
  obtain ⟨hp,he⟩ := F.shifted hn hj
  rw [lt_div_iff₀ (F.upper_pos hn hj),denomCost,D.before_window,mul_assoc (D.window*D.latePenalty)]
  apply mul_lt_mul_of_pos_left _ (mul_pos D.window_pos D.penalty_pos)
  have hu := mul_le_of_le_one_left hp.le D.before_small
  exact (mul_le_mul_of_nonneg_right (hu.trans he) D.gp.le).trans_lt
    (mul_lt_mul_of_pos_left D.first_credit (hp.trans_le he))

def carry (q : ℝ) :=
  (F.v-D.τ)/(D.i-D.τ)*((D.β-D.τ)/(D.k-D.τ))*((q-D.β)/(q-D.τ))*F.point

theorem draw_low {p q : ℝ} (hn : D.ν < D.m) (hj : D.j < p) (hq : p < q) :
    D.window*D.latePenalty*F.carry q <
      F.draw p q*(q-D.β)*F.point := by
  have h := mul_lt_mul_of_pos_right (F.floor_fee hn hj)
    (mul_pos (mul_pos (mul_pos (div_pos (sub_pos.mpr F.tv) (sub_pos.mpr D.τi))
      (div_pos (sub_pos.mpr D.τβ) (sub_pos.mpr D.τk)))
      (div_pos (sub_pos.mpr (qb hj hq)) (sub_pos.mpr (D.τj.trans (hj.trans hq))))) F.point_pos)
  unfold carry draw
  convert h using 1
  ring

end
end SPR.N9.Twelve.Frame.Fifth
