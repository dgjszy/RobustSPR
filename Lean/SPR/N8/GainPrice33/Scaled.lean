import SPR.N8.GainPrice33.Whole

/-!
# One common scaling for both residues
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

/-- The comparison rescales the readings but leaves the contacts unchanged. -/
def scaled : R.gainScene.Poles where
  P := R.P
  Q := R.Q
  g := R.g
  A := R.left / R.V₀
  b := R.right / R.V₀
  gp := H.gp
  gz := sub_lt_sub_left H.h1 _
  Ap := div_pos H.left_pos H.V₀_pos
  bp := div_pos H.right_pos H.V₀_pos
  pp := H.Pp
  pd := sub_lt_sub_right H.pδ _
  dq := sub_lt_sub_right H.dq _
  ql := by rw [R.gain_L];exact sub_lt_sub_right H.ql _

theorem scaled_first (hv : 1 ≤ R.χ R.v) :
    H.scaled.A / (R.gainScene.E - H.scaled.g) + H.scaled.b / (R.gainScene.E + R.gainScene.L)
      ≤ 1 := by
  rw [R.gain_E, R.gain_L]
  change R.left / R.V₀ / (R.E - R.g) + R.right / R.V₀ / (R.E + R.L) ≤ 1
  rw [show R.E - R.g=R.h - R.v by unfold Frame.E Frame.g;ring,
    show R.E + R.L=R.l - R.v by unfold Frame.E Frame.L;ring,
    div_right_comm, div_right_comm R.right, ← add_div, div_le_one H.V₀_pos]
  exact H.reserve_v hv

theorem scaled_second (p : R.AtPi) (hx : 1 ≤ R.χ 1) :
    1 + R.m * R.gainScene.price ≤ H.scaled.A / (R.gainScene.z - H.scaled.g)+
      H.scaled.b / (R.gainScene.z + R.gainScene.L) := by
  rw [R.gain_L]
  change _ ≤ R.left / R.V₀ / (R.z - R.g) + R.right / R.V₀ / (R.z + R.L)
  rw [show R.z - R.g=R.h - 1 by unfold Frame.z Frame.g;ring,
    show R.z + R.L=R.l - 1 by unfold Frame.z Frame.L;ring,
    div_right_comm, div_right_comm R.right, ← add_div, le_div_iff₀ H.V₀_pos, mul_comm]
  exact H.whole_price p hx

theorem scaled_readings (p : R.AtPi) (h : R.Steep)
    (hv : 1 ≤ R.χ R.v) (hx : 1 ≤ R.χ 1) (hy : 1 ≤ R.χ R.y) :
    H.scaled.Readings := by
  refine ⟨H.scaled_first hv, H.scaled_second p hx, ?_, ?_⟩
  · rw [R.gain_n]
    change 1 / R.n < H.poles.b / R.V₀ / R.scene.L * (1 - H.poles.aR)-
      H.poles.A / R.V₀ / H.poles.g * (1 - H.poles.aL)
    rw [div_right_comm, div_right_comm H.poles.A, div_mul_eq_mul_div,
      div_mul_eq_mul_div (H.poles.A / H.poles.g), ← sub_div, H.recover, lt_div_iff₀ H.V₀_pos]
    exact (mul_lt_of_lt_one_right (one_div_pos.mpr H.np) H.V₀_lt).trans (H.intercept_gt h)
  · change R.D * R.gainScene.j < H.poles.A / R.V₀ / H.poles.g * H.poles.aL-
      H.poles.b / R.V₀ / R.scene.L * H.poles.aR
    rw [div_right_comm, div_right_comm H.poles.b, div_mul_eq_mul_div,
      div_mul_eq_mul_div (H.poles.b / R.scene.L), ← sub_div, H.parts, lt_div_iff₀ H.V₀_pos]
    exact (mul_lt_of_lt_one_right (mul_pos H.Dp (H.gain_valid p).jp) H.V₀_lt).trans
      (H.gain_loss p hy (H.intercept_bound h))

/-- The readings for the pivot π cannot all have gain at least one. -/
theorem no_pi (p : R.AtPi) (h : R.Steep)
    (hv : 1 ≤ R.χ R.v) (hx : 1 ≤ R.χ 1) (hy : 1 ≤ R.χ R.y) : False :=
  H.scaled.exclude (H.gain_valid p) (H.scaled_readings p h hv hx hy)

end Valid

end
end SPR.N8.Tail33
