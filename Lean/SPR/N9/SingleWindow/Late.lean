import SPR.N9.SingleWindow.Whole

/-!
# Cost of the late contact in reciprocal frequencies
-/
noncomputable section
namespace SPR.N9.SingleScale.Layout
variable (t : Layout)

def weight (z : ℝ) := (1 - t.r * z) * (1 - t.s * z) / ((1 - t.c * z) * (1 - t.η * z))
def extra := t.φ * t.Z * t.weight t.X * (t.I - t.X)

theorem weight_X :
    t.weight t.X = (t.x - t.r) * (t.x - t.s) / ((t.x - t.c) * (t.x - t.η)) := by
  have he (a : ℝ) : 1 - a * t.X = (t.x - a) / t.x := by
    have hp := t.xp
    rw [X]
    field_simp
  rw [weight,he,he,he,he,div_mul_div_comm,div_mul_div_comm,
    div_div_div_cancel_right₀ (mul_pos t.xp t.xp).ne']

theorem weight_pos : 0 < t.weight t.X := by
  rw [weight_X]
  exact div_pos (mul_pos (sub_pos.mpr (t.rw.trans t.xw)) (sub_pos.mpr t.sx))
    (mul_pos (sub_pos.mpr (t.cw.trans t.xw)) (sub_pos.mpr (t.ew.trans t.xw)))

theorem extra_pos : 0 < t.extra :=
  mul_pos (mul_pos (mul_pos t.φp t.Zp) t.weight_pos) (sub_pos.mpr (t.XT.trans t.TI))

theorem late_factor :
    (t.i - t.x) / t.i * (t.d / (t.d - t.x)) * (t.D - t.X) = t.I - t.X := by
  have hx := t.xp
  have hi := one_pos.trans t.wi
  have hd := one_pos.trans t.dp
  have he := sub_ne_zero.mpr t.dx.ne
  rw [D,I,X]
  field_simp
  ring

theorem late_eq :
    t.amount t.x * (t.Z / t.M) * ((t.D - t.X) / (t.x - t.η)) = t.extra := by
  rw [extra,φ,weight_X,← late_factor,amount,H]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

theorem late_cost (he : t.amount t.x * (t.Z / t.M) < t.μ * (t.x - t.η)) :
    t.extra < t.μ * (t.D - t.X) := by
  have hx := sub_pos.mpr (t.ew.trans t.xw)
  rw [← t.late_eq]
  refine (mul_lt_mul_of_pos_right he (div_pos (sub_pos.mpr t.XD) hx)).trans_eq ?_
  rw [mul_assoc,mul_div_cancel₀ _ hx.ne']

end SPR.N9.SingleScale.Layout
end
