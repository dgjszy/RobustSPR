import SPR.N9.Cross.Charge
import SPR.N9.Cross.Distance

/-!
# The strict central chord leaves a positive pole budget
-/

namespace SPR.N9.Cross

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

variable {g o : ℝ}

private theorem right_step {z : ℝ} (hz : L.v < z) :
    L.gain z = -Real.log (1 + L.dt * L.right z) := by
  rw [L.rfrac hz,Real.log_div (sub_pos.mpr (L.uv.trans hz)).ne' (sub_pos.mpr hz).ne']
  unfold gain step changeLog
  rw [← neg_sub z L.v,← neg_sub z L.u,Real.log_neg_eq_log,Real.log_neg_eq_log]
  ring

private theorem pole_step (hg : 0 < g) :
    L.gain (-g) = -Real.log (1 - L.dt * L.left (-g)) := by
  have hu := (neg_neg_of_pos hg).trans L.upos
  rw [L.lfrac hu,Real.log_div (sub_pos.mpr hu).ne' (sub_pos.mpr (hu.trans L.uv)).ne']
  unfold gain step changeLog
  ring

theorem saving (hg : L.Pole g) (ho : L.d < o) (hk : o < L.k) :
    L.right L.d - L.right o <
      (L.right L.p - L.right L.z - L.left (-g)) * (1 + L.dt * L.right o) := by
  have hw := L.vd.trans ho
  have h := L.budget hg hw hk
  rw [L.right_step L.vp,L.pole_step hg.pos,L.right_step L.vd,L.right_step L.vz,
    L.right_step hw] at h
  have ht := L.tp
  have hp := L.rp L.vp
  have hl := L.rp L.vz
  have hd := L.rp L.vd
  have hi := L.rp hw
  have hu := (neg_neg_of_pos hg.pos).trans L.upos
  have hν := L.lp (hu.trans L.uv)
  have hn := sub_pos.mpr (L.gap hu)
  have hc : (1 + L.dt * L.right L.d) * (1 + L.dt * L.right L.z) <
      (1 + L.dt * L.right o) * (1 + L.dt * L.right L.p) * (1 - L.dt * L.left (-g)) := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hn.ne',
      Real.log_mul (by positivity) (by positivity)]
    linarith only [h]
  have h₁ := mul_lt_mul_of_pos_right (L.rr ho L.vd) (mul_pos (sq_pos_of_pos ht) hl)
  have h₂ := mul_pos (mul_pos (mul_pos (sq_pos_of_pos ht) hp) hν)
    (add_pos one_pos (mul_pos ht hi))
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [hc,h₁,h₂]
end Frame

end
end SPR.N9.Cross

