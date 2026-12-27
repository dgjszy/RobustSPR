import SPR.N9.SingleWindow.Outer

/-!
# Reinsert the measured premium at x

All the remaining strictness may come from the first factor.
-/
noncomputable section
namespace SPR.N9.SinglePremium
open Twelve SingleWindow
variable (D : Frame)

def gain := far D D.l / far D D.j
def debit := far D D.δ / far D D.ν

theorem gain_pos : 0 < gain D :=
  div_pos (far_pos D (D.xj'.trans (D.jδ.trans D.δl))) (far_pos D D.xj')

theorem debit_pos : 0 < debit D :=
  div_pos (far_pos D (D.xν'.trans D.νδ)) (far_pos D D.xν')

theorem increase : gain D * D.premium D.τ = D.premium D.x := by
  have ha := sub_pos.mpr D.xj'
  have hb := sub_pos.mpr D.τl
  have hc := sub_pos.mpr D.τj
  unfold gain far Frame.premium
  field_simp

theorem back : debit D * D.back D.τ < D.back D.x := by
  have ht := D.xν'.trans D.νδ
  have hz := ratio D D.τx ht D.δn
  have hu := sub_pos.mpr D.xν'
  have hv := sub_pos.mpr D.τν
  have hd := sub_pos.mpr ht
  have hf := sub_pos.mpr (D.τx.trans ht)
  rw [div_lt_div_iff₀ hf hd] at hz
  unfold debit far Frame.back
  field_simp
  linarith only [hz]

theorem retain :
    debit D * gain D * seed D D.τ < seed D D.x := by
  have ha := div_pos (sub_pos.mpr D.ατ) (D.αp.trans D.ατ)
  have hf : 0 < D.premium D.τ := div_pos (sub_pos.mpr D.τl) (sub_pos.mpr D.τj)
  have hg : 0 < D.back D.τ := div_pos (sub_pos.mpr D.τn) (sub_pos.mpr D.τν)
  have he : 0 < D.risk D.τ := div_pos (sub_pos.mpr D.τk) (sub_pos.mpr D.τβ)
  have hb := mul_lt_mul_of_pos_left (back D) (mul_pos (gain_pos D) hf)
  rw [increase] at hb
  have hv := seed_gain D D.τx
  have hk : D.risk D.τ < D.risk D.x := ratio D D.τx D.xβ D.βk
  have ht := mul_pos (mul_pos (gain_pos D) hf) (mul_pos (debit_pos D) hg)
  rw [increase] at ht
  have hh := mul_lt_mul hb hk.le he (ht.trans hb).le
  refine lt_of_eq_of_lt ?_ (mul_lt_mul hv hh.le (mul_pos ht he) (ha.trans hv).le)
  rw [← increase,seed,Frame.bundle]
  ac_rfl

end SPR.N9.SinglePremium
end
