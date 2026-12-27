import SPR.N9.SingleWindow.Whole

/-!
# Keep both positive odd discounts when taking out the factor z − 1
-/
noncomputable section
namespace SPR.N9.SingleScale.Layout
variable (t : Layout)

def boost (z : ℝ) :=
  t.κ / (1 - z * t.κ) + t.N / (1 - z * t.N) * (1 + (z - 1) * (t.κ / (1 - z * t.κ)))
def recovery (z : ℝ) :=
  1 + (1 - t.η) / z - (1 - t.η) / z * t.boost z

private theorem pole {u z : ℝ} (hp : 0 < u) (hz : z < u) :
    (u - 1) / (u - z) = 1 + (z - 1) * (1 / u / (1 - z * (1 / u))) := by
  have hh := sub_pos.mpr hz
  have he : 0 < 1 - z * (1 / u) := by rw [mul_one_div]; exact sub_pos.mpr ((div_lt_one hp).mpr hz)
  field_simp
  ring

theorem discount {z : ℝ} (hz : z < t.i) :
    t.refund z = 1 / z * (1 + (z - 1) * t.boost z) := by
  have hb := hz.trans (t.ix.trans t.xb)
  rw [refund,pole t.βp hb,pole t.np (hb.trans t.bn),boost,κ,N]
  ring

theorem recover {z : ℝ} (hp : 0 < z) (hz : z < t.i) :
    (z - t.η) - (1 - t.η) * t.refund z = (z - 1) * t.recovery z := by
  rw [t.discount hz,recovery]
  field_simp
  ring

theorem early_product {z : ℝ} (hz : t.s < z) (hi : z < t.i)
    (he : t.amount z < t.μ * ((z - t.η) - (1 - t.η) * t.refund z)) :
    (z - t.r) * (z - t.s) * (1 - z * t.I) * (1 - z * (1 / t.h)) <
      t.μ * (z - t.c) * (z - 1) * t.recovery z * (1 - z * t.D) := by
  have hc := sub_pos.mpr (t.cs.trans hz)
  have hd := sub_pos.mpr (hi.trans (t.iu.trans (t.uv.trans t.vd)))
  have hi' := one_pos.trans t.wi
  have hh := t.hp
  have hd' := one_pos.trans t.dp
  rw [t.recover (t.sp.trans hz) hi,amount] at he
  rw [I,D]
  field_simp at he ⊢
  linarith only [he]

end SPR.N9.SingleScale.Layout
end
