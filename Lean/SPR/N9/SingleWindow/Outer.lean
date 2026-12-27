import SPR.N9.SingleWindow.Tail
import SPR.N9.SingleWindow.Physical

/-!
# The same ratio inequality at x with the true last even pole retained
-/
noncomputable section
namespace SPR.N9.SingleWindow
open Twelve
variable (D : Frame)

theorem mass_pos : 0 < D.mass :=
  div_pos (mul_pos (sub_pos.mpr D.τr) (sub_pos.mpr D.τs))
    (mul_pos (sub_pos.mpr D.τc) (sub_pos.mpr D.τη))

theorem exact_x (h : D.Live) : burden D D.x = D.g * (D.x - D.η) := by
  have hx := D.αp.trans (D.ατ.trans D.τx)
  have hc := D.cs.trans D.sx'
  have he := h.middle
  rw [identity D hx hc D.dx.ne D.xj' D.xβ D.xν'] at he
  have hb : base D D.x < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hc) (sub_neg.mpr D.dx)) (sub_pos.mpr D.xj')
  have hm := (mul_neg_of_neg_of_pos hb (pot_pos D hx D.xβ D.xν')).ne
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hm)).symm

def far (t : ℝ) := (t - D.x) / (t - D.τ)
theorem far_pos {t : ℝ} (h : D.x < t) : 0 < far D t :=
  div_pos (sub_pos.mpr h) (sub_pos.mpr (D.τx.trans h))

theorem cost_x (h : D.Live) :
    rate D D.x * (far D D.δ / far D D.ν) < D.mass * (D.x - D.η) := by
  have ht := D.xν'.trans D.νδ
  have hz := ratio D D.τx ht D.δn
  have hj : far D D.δ / far D D.ν * D.back D.τ ≤ D.back D.x := by
    have hu := sub_pos.mpr D.xν'
    have hv := sub_pos.mpr D.τν
    have hd := sub_pos.mpr ht
    have hf := sub_pos.mpr (D.τx.trans ht)
    rw [div_lt_div_iff₀ hf hd] at hz
    unfold far Frame.back
    field_simp
    linarith only [hz]
  have hp := div_pos (far_pos D ht) (far_pos D D.xν')
  have hr : 0 < rate D D.x :=
    mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (div_pos (mul_pos (sub_pos.mpr (D.rs'.trans D.sx'))
        (sub_pos.mpr D.sx')) (sub_pos.mpr (D.cs.trans D.sx')))
        (div_neg_of_neg_of_pos (sub_neg.mpr (D.id'.trans D.dx)) (sub_pos.mpr D.τi)))
      (div_pos (sub_pos.mpr (D.xβ.trans D.βh)) (sub_pos.mpr D.τh)))
      (div_neg_of_pos_of_neg (sub_pos.mpr D.τd) (sub_neg.mpr D.dx))
  have he := charge_rate D h D.τx le_rfl hj hp hr
  rw [exact_x D h] at he
  apply (mul_lt_mul_iff_right₀ D.gp).mp
  linarith only [he]

end SPR.N9.SingleWindow
end
