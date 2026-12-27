import SPR.N9.SingleEnclosure.Ceiling
import SPR.N9.SingleLate.Fall

/-!
# Two consequences of the same positive product

There is no division by a lower bound on X. In particular these
inequalities apply on the initial face whose dyadic bound is zero.
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
open SingleBill (inc_le)

variable {v : State} {t : Layout} {l : Ceiling} {f : Early}

theorem from_odds {A x n : ℕ} {Y : ℝ}
    (hi : t.I ≤ val A) (hx : val x ≤ t.X) (hy : 0 ≤ Y) (hy' : Y ≤ 1)
    (hn : val n ≤ 1 - t.X * (1 - Y) / t.I) :
    val (inc (mulU A (scale - n)) x) ≤ Y := by
  apply inc_le hy
  have hd : t.X * (1 - Y) / t.I ≤ 1 - val n := by linarith only [hn]
  have hr := (div_le_iff₀ t.Ip).mp hd
  have hp := div_nonneg (mul_nonneg t.Xp.le (sub_nonneg.mpr hy')) t.Ip.le
  have he := prod_upper hi (diff_upper unit.ge (le_refl (val n))) (hp.trans hd)
  refine (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hy')).trans ?_
  rw [mul_comm]
  exact hr.trans ((mul_comm _ _).trans_le he)

theorem m_i (u : Laws t) (a : Fits v t) (h : First f t) :
    val (inc (mulU f.I (scale - fall v.i f.a)) v.x) ≤ t.M := by
  apply from_odds h.I a.x t.Mp.le t.M1.le
  rw [N_eq]
  exact (reduced u a h).le

theorem z_i (u : Laws t) (a : Fits v t) (h : First f t) :
    val (inc (mulU f.I (scale - rootD (fall v.i f.a))) v.x) ≤ t.Z :=
  from_odds h.I a.x t.Zp.le t.Z1.le (small_root u a h).le

theorem rise_K (a : Fits v t) (c : Third l t) :
    val (hi v.K (inc l.k v.x)) ≤ t.K := by
  refine lower_hi a.K (inc_le t.Kp.le ?_)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right a.x (sub_pos.mpr (K1 t)).le).trans
    ((κ_eq t).trans_le c.k)

theorem m_N (a : Fits v t) (c : Third l t) :
    val (inc l.N v.x) ≤ t.M := by
  refine inc_le t.Mp.le ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right a.x (sub_pos.mpr t.M1).le).trans
    ((N_eq t).trans_le c.N)

theorem z_m (u : Laws t) (a : Fits v t) (h : First f t) :
    val (divD (fall v.x f.a) v.M) ≤ t.Z := by
  apply down t.Zp.le
  exact (small_x u a h).le.trans ((mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_left a.M t.Zp.le))

theorem z_x (u : Laws t) (a : Fits v t) (h : First f t) :
    val (rootD (fall v.x f.a)) ≤ t.Z := by
  refine (root_lower _).trans (Real.sqrt_le_iff.mpr ⟨t.Zp.le,?_⟩)
  rw [sq]
  exact (small_x u a h).le.trans (mul_le_mul_of_nonneg_right t.MZ.le t.Zp.le)

end SPR.N9.SingleLate
end
