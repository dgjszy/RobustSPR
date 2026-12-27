import SPR.N8.Corridor566.Even
import SPR.N8.Corridor566.Middle

/-!
# The two lower contacts read the same even width
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene.Valid

variable {D : Scene} (V : D.Valid)

include V

theorem diff (t : ℝ) : D.S t = D.P t - D.X t * D.E t := by
  rw [V.identity, E, S]
  ring

theorem at_zero :
    D.a ^ 2 * D.b ^ 2 * D.m ^ 2 * D.L 0 = D.r * D.s * D.h * D.l * D.E 0 := by
  have h := V.start
  rw [V.diff, sub_eq_zero, X, P] at h
  simpa only [mul_pow, zero_sub, neg_sq, sub_zero] using h

theorem at_x :
    (D.x - D.a) ^ 2 * (D.x - D.b) ^ 2 * (D.m - D.x) ^ 2 * D.L D.x =
      (D.x - D.r) * (D.x - D.s) * (D.h - D.x) * (D.l - D.x) * D.E D.x := by
  have h := V.middle
  rw [V.diff, sub_eq_zero, X, P, show D.r - D.x = -(D.x - D.r) by ring,
    show D.s - D.x = -(D.x - D.s) by ring, neg_mul_neg, mul_pow, mul_pow,
      show (D.x - D.m) ^ 2 = (D.m - D.x) ^ 2 by ring] at h
  exact h

theorem comparison :
    (D.x - D.a) ^ 2 * (D.x - D.b) ^ 2 * (z D.x D.m) ^ 2 * (z D.x D.p) ^ 2 *
      (D.r * D.s) * (D.E 0 / D.E D.x) <
      D.a ^ 2 * D.b ^ 2 * ((D.x - D.r) * (D.x - D.s)) * z D.x D.h * z D.x D.l := by
  have hm := D.xp.trans D.xm
  have hp := D.xp.trans D.xp'
  have hh := D.xp.trans D.xh
  have hl := D.xp.trans D.xl
  have he := (V.sheet D.ix.le le_rfl).1
  have hg := V.growth 0 D.x le_rfl D.xp D.xp'
  rw [sub_zero] at hg
  have ha := sub_pos.mpr (D.aw.trans D.wx)
  have hb := sub_pos.mpr (D.bw.trans D.wx)
  have hx := sub_pos.mpr D.xm
  have hw := mul_lt_mul_of_pos_left hg
    (mul_pos (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)) (sq_pos_of_pos hx))
  rw [← mul_assoc, ← mul_assoc _ (D.L D.x), V.at_x] at hw
  have ha' := D.ap
  have hb' := D.bp
  have hq := mul_lt_mul_of_pos_right hw
    (mul_pos (mul_pos (sq_pos_of_pos ha') (sq_pos_of_pos hb')) (sq_pos_of_pos hm))
  have eq := V.at_zero
  unfold z
  field_simp
  convert hq using 1
  · calc
      _ = (D.x - D.a) ^ 2 * (D.x - D.b) ^ 2 * (D.m - D.x) ^ 2 * (D.p - D.x) ^ 2 *
          (D.r * D.s * D.h * D.l * D.E 0) := by simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = _ := by rw [← eq]; simp only [mul_assoc, mul_comm, mul_left_comm]
  · simp only [mul_assoc, mul_comm, mul_left_comm]

end Scene.Valid

end
end SPR.N8.Corridor566
