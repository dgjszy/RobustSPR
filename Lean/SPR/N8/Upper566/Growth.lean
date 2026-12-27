import SPR.N8.Upper566.Restore

/-!
# Transport the true upper quadratic without assuming a negative-axis sign
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

namespace Reading.Valid

variable {R : Reading} (V : R.Valid)

include V

theorem compare {t y : ℝ} (ht : 0 ≤ t) (hy : t < y) (hp : y < V.scene.p) :
    V.scene.L t * (V.scene.p - y)^2 < V.scene.L y * (V.scene.p - t)^2 := by
  have he : R.back y < R.p := (R.back_lt (show y < R.at' R.p from hp)).trans_eq (R.back_eq _)
  have hh := Late566.PairPrice.compare V.radius (R.back_pos ht).le (R.back_lt hy) he
  rw [R.diff, R.diff] at hh
  change R.L.val (R.back t)/R.unit^2 * (R.at' R.p-y)^2 <
    R.L.val (R.back y)/R.unit^2 * (R.at' R.p-t)^2
  have hu := R.unit_pos
  field_simp
  rw [mul_pow, mul_pow] at hh
  exact lt_of_mul_lt_mul_left (by linear_combination hh) (sq_nonneg R.unit)

theorem positive {t : ℝ} (ht : 0 ≤ t) (hp : t < V.scene.p) : 0 < V.scene.L t := by
  have he : R.back t < R.p := (R.back_lt (show t < R.at' R.p from hp)).trans_eq (R.back_eq _)
  exact div_pos (Late566.PairPrice.positive V.radius (R.back_pos ht) he)
    (sq_pos_of_pos R.unit_pos)

theorem smooth {t : ℝ} (ht : 0 < t) (hp : t < V.scene.p) :
    ∃ e, HasDerivAt V.scene.L e t ∧ (V.scene.p-t)*e + 2*V.scene.L t > 0 ∧
        (V.scene.τ+t)*e < 2*V.scene.L t := by
  have he : R.back t < R.p := (R.back_lt (show t < R.at' R.p from hp)).trans_eq (R.back_eq _)
  have hr := R.back_pos ht.le
  have hx := Late566.PairPrice.slope V.radius hr.le he
  have hy := Late566.PairPrice.point V.radius hr.le he
  have hd : HasDerivAt R.back R.unit t := by
    simpa only [mul_one]  using! (((hasDerivAt_id' t).const_mul R.unit).const_add R.τ)
  have hl : HasDerivAt V.scene.L (2*(R.back t-R.L.m)*R.unit/R.unit^2) t := by
    change HasDerivAt R.residual _ _
    unfold Reading.residual Twin.Pair.val Twin.quad
    convert (((hd.pow 2).sub (hd.const_mul (2*R.L.m))).add_const R.L.p).div_const
      (R.unit^2) using 1
    ring
  have hu := R.unit_pos
  refine ⟨_, hl, ?_, ?_⟩
  · change 0 < (R.at' R.p-t)*_ + 2*(R.L.val (R.back t)/R.unit^2)
    field_simp
    rw [R.diff] at hx
    linarith only [hx]
  · change _ < 2*(R.L.val (R.back t)/R.unit^2)
    field_simp
    have hh := V.back_time t
    unfold Twin.Pair.val Twin.quad
    linear_combination hy - (R.back t-R.L.m)*hh

end Reading.Valid

end
end SPR.N8.Upper566
