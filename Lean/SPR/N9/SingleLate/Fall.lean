import SPR.N9.SingleEnclosure.Early

/-!
# The even-width comparison at two reciprocal roots

All floors and ceilings below refer to the same normalized even block.
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
variable {v : State} {f : Early} {t : Layout}

theorem floor_at {x a : ℕ} {y : ℝ} (ha : val a ≤ t.a)
    (hx : val x ≤ y) (hu : y < 1) :
    val (fall x a) ≤ t.minimum y := by
  have hp := (nn _).trans hx
  have hh := (mul_le_of_le_one_left hp t.aw.le).trans_lt hu
  have he := diff_upper unit.ge (prod_lower ha hx)
  exact ratio_lower (prod_lower ha (sqL hx))
    (prod_upper he (diff_upper unit.ge hx) (sub_pos.mpr hu).le)
    (mul_pos (sub_pos.mpr hh) (sub_pos.mpr hu))

theorem small_i (u : Laws t) (a : Fits v t) (h : First f t) :
    val (fall v.i f.a) < (1 - t.N / t.I) * (1 - t.X * (1 - t.Z) / t.I) :=
  (floor_at h.a a.i t.I1).trans_lt u.volumes.at_i

theorem small_x (u : Laws t) (a : Fits v t) (h : First f t) :
    val (fall v.x f.a) < t.M * t.Z :=
  (floor_at h.a a.x t.X1).trans_lt u.volumes.at_n

theorem before_i (t : Layout) :
    0 < 1 - t.N / t.I := sub_pos.mpr ((div_lt_one t.Ip).mpr (t.nk.trans (t.kX.trans t.XI)))

theorem short_i (t : Layout) :
    1 - t.N / t.I ≤ 1 - t.X * (1 - t.Z) / t.I := by
  rw [← N_eq t]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left t.MZ.le _) t.Xp.le) t.Ip.le) _

theorem short_one (t : Layout) : 1 - t.X * (1 - t.Z) / t.I < 1 :=
  sub_lt_self _ (div_pos (mul_pos t.Xp (sub_pos.mpr t.Z1)) t.Ip)

theorem reduced (u : Laws t) (a : Fits v t) (h : First f t) :
    val (fall v.i f.a) < 1 - t.N / t.I :=
  (small_i u a h).trans_le (mul_le_of_le_one_right (before_i t).le (short_one t).le)

theorem small_root (u : Laws t) (a : Fits v t) (h : First f t) :
    val (rootD (fall v.i f.a)) < 1 - t.X * (1 - t.Z) / t.I := by
  have hp := (before_i t).trans_le (short_i t)
  refine (root_lower _).trans_lt ((Real.sqrt_lt' hp).mpr ?_)
  rw [sq]
  exact (small_i u a h).trans_le (mul_le_mul_of_nonneg_right (short_i t) hp.le)

end SPR.N9.SingleLate
end
