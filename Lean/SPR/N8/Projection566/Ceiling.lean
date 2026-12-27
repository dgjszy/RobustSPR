import SPR.N8.Projection566.Gap

/-!
# Bounds for the middle reciprocal and the scaled last distance
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

def distance := P.M * P.X / (1-P.g*P.X)

theorem dp : 0 < P.distance :=
  div_pos (mul_pos P.Mp P.Xp) (sub_pos.mpr P.gX)

theorem gap_loss : (1-P.c)*P.gap < 1 := by
  let D := P.src
  have ht := D.up_s
  have hu := D.ws.trans ht
  have he := D.up_inc D.ae D.ηw
  have hh : D.s < D.up D.a^2 * D.up D.η := by
    rw [sq]
    exact ht.trans ((lt_mul_of_one_lt_right (D.up_pos D.aw) hu).trans
      (lt_mul_of_one_lt_right (by have := D.up_pos D.aw; positivity) (hu.trans he)))
  have h := P.bound
  rw [P.gap_eq] at h
  have hr : 1+P.o*P.gap < D.up D.c := by
    apply h.trans
    apply (div_lt_iff₀ (D.sp.trans hh)).mpr
    rw [mul_comm P.g]
    exact mul_lt_mul_of_pos_left hh (D.up_pos D.cw)
  change _ < P.src.up P.src.c at hr
  rw [P.src.up_eq P.src.cw] at hr
  have hh' : P.gap < 1/(1-P.c) :=
    lt_of_mul_lt_mul_left (lt_of_add_lt_add_left hr) P.op.le
  rw [mul_comm]
  exact (lt_div_iff₀ (sub_pos.mpr P.c1)).mp hh'

theorem distance_bound : P.distance < P.gap * (1-P.N) := by
  have hd := sub_pos.mpr P.gD
  have hg := sub_pos.mpr P.gX
  have hn := sub_pos.mpr P.N1
  have h : P.M*P.X < P.D-P.N := by
    rw [P.N_eq]
    linarith only [P.XD]
  unfold distance gap
  rw [div_mul_eq_div_div, div_mul_cancel₀ _ hn.ne']
  exact ((div_lt_div_iff_of_pos_right hg).mpr h).trans_le
    (div_le_div_of_nonneg_left (sub_pos.mpr (P.NX.trans P.XD)).le
      hd (sub_le_sub_left (mul_le_mul_of_nonneg_left P.XD.le P.gp.le) _))

theorem distance_cap : P.distance < P.Θ :=
  P.distance_bound.trans (mul_lt_mul_of_pos_right P.cap (sub_pos.mpr P.N1))

theorem θp : 0 < P.Θ := P.dp.trans P.distance_cap

theorem D_cap : P.D < (P.N+P.Θ)/(1+P.g*P.Θ) := by
  have h := P.cap
  rw [gap, div_lt_iff₀ (mul_pos (sub_pos.mpr P.gD) (sub_pos.mpr P.N1))] at h
  rw [lt_div_iff₀ (add_pos zero_lt_one (mul_pos P.gp P.θp)), Θ]
  linarith only [h]

theorem small_x : P.o*P.distance < 1-P.N := by
  have h := mul_lt_mul_of_pos_left P.distance_bound P.op
  rw [← mul_assoc] at h
  exact h.trans (mul_lt_of_lt_one_left (sub_pos.mpr P.N1) P.small)

theorem loss_x : (1-P.c)*P.distance < 1-P.N := by
  have h := mul_lt_mul_of_pos_left P.distance_bound (sub_pos.mpr P.c1)
  rw [← mul_assoc] at h
  exact h.trans (mul_lt_of_lt_one_left (sub_pos.mpr P.N1) P.gap_loss)

end Profile

end
end SPR.N8.Projection566
