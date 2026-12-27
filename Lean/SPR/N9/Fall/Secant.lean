import SPR.N9.Fall.Contact
import SPR.N9.Fall.Apply

/-!
# Gain times a positive difference across the third cell
-/

namespace SPR.N9.Fall

noncomputable section


open Polynomial Bands Normal Ratio

namespace Frame

variable (F : Frame)


def bill (e t : ℝ) := F.block t / ((t-e)*(t-F.ξ))
def tax (e t : ℝ) := t*(t-F.c)/((t-e)*F.J t)

private theorem piece {e t : ℝ} (he : e ≤ F.r) (hu : F.s < t) (hv : t ≤ F.v) :
    (F.gain * F.tax e t) * ((t-e)*(t-F.ξ)*F.J t) = F.gain * F.odd t ∧
    F.bill e t * ((t-e)*(t-F.ξ)*F.J t) = F.block t * F.J t := by
  have hp := sub_pos.mpr (he.trans_lt (F.rs.trans hu))
  have hq := sub_pos.mpr (F.ξs.trans hu)
  have hj := F.jp (hv.trans_lt F.vd)
  unfold bill tax odd
  constructor <;> field_simp

variable {F} {e : ℝ}

theorem Pole.first (he : F.Pole e) (u : Pin F.D 3 false) :
    F.gain * F.tax e u.t < F.bill e u.t := by
  have hu : F.s < u.t := u.left 3 (by decide) (by decide)
  have hv : u.t < F.v := (u.before false false 1 (by decide) (by decide)).trans F.iv
  have hp := mul_pos (mul_pos (sub_pos.mpr (he.le.trans_lt (F.rs.trans hu)))
    (sub_pos.mpr (F.ξs.trans hu))) (F.jp (hv.trans F.vd))
  obtain ⟨h₁,h₂⟩ := F.piece he.le hu hv.le
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [h₁,h₂]
  exact F.left_price u

theorem Pole.second (he : F.Pole e) : F.bill e F.v < F.gain * F.tax e F.v := by
  have hp := mul_pos (mul_pos (sub_pos.mpr (he.le.trans_lt F.rv))
    (sub_pos.mpr F.ξv)) (F.jp F.vd)
  obtain ⟨h₁,h₂⟩ := F.piece he.le F.sv le_rfl
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [h₁,h₂]
  exact F.right_price

theorem Pole.slope (he : F.Pole e) {u : ℝ} (hu : F.s < u) (hv : u < F.v) :
    (F.v-u) * ((F.v-F.r)/(F.v-e)) < F.bill e F.v - F.bill e u := by
  let Z (t : ℝ) := (t-F.s)*(t-F.α)/(t-F.ξ)
  let Y (t : ℝ) := (t-F.r)/(t-e)
  have hr := F.rs.trans hu
  have h₀ := sub_pos.mpr (he.le.trans_lt hr)
  have h₁ := sub_pos.mpr (he.le.trans_lt F.rv)
  have h₂ := sub_pos.mpr (F.ξs.trans hu)
  have h₃ := sub_pos.mpr F.ξv
  have hh : F.v-u < Z F.v - Z u := by
    have hp := mul_pos (mul_pos (sub_pos.mpr F.αξ) (sub_pos.mpr F.ξs)) (sub_pos.mpr hv)
    unfold Z
    field_simp
    linarith only [hp]
  have hY : Y u ≤ Y F.v := by
    apply (div_le_div_iff₀ h₀ h₁).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr he.le) (sub_pos.mpr hv).le]
  have hp : 0 < Z u := div_pos
    (mul_pos (sub_pos.mpr hu) (sub_pos.mpr (F.αs.trans hu))) h₂
  have heq (t : ℝ) : F.bill e t = Z t * Y t := by
    unfold bill block Z Y
    rw [div_mul_div_comm]
    congr 1 <;> ac_rfl
  rw [heq,heq]
  have hy : 0 < Y F.v := div_pos (sub_pos.mpr F.rv) h₁
  change (F.v-u) * Y F.v < _
  exact (mul_lt_mul_of_pos_right hh hy).trans_le
    (by rw [sub_mul]; exact sub_le_sub_left (mul_le_mul_of_nonneg_left hY hp.le) _)

end Frame

end
end SPR.N9.Fall

