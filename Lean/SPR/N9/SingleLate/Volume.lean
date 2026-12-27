import SPR.N9.SingleLate.Fraction
import SPR.N9.SingleLate.Due

/-!
# Enclose the last four fractional gaps without comparing J and M
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
open SingleBill (inc_le)
variable {v : State} {t : Layout} {l : Ceiling} {f : Early}
variable (u : Laws t) (a : Fits v t) (h : First f t) (c : Third l t)
include u a h c

theorem m_le : val (volume v f l).m ≤ t.M := by
  have hm := (rise_K a c).trans (t.KH.trans t.HM).le
  have hf := (small_x u a h).le.trans (mul_le_of_le_one_right t.Mp.le t.Z1.le)
  exact lower_hi (lower_hi (lower_hi a.m (m_i u a h)) (m_N a c)) (lower_hi hm hf)

theorem z_le : val (volume v f l).z ≤ t.Z := by
  have hm := m_le u a h c
  exact lower_hi (lower_hi (lower_hi (lower_hi a.z (hm.trans t.MZ.le))
    (z_x u a h)) (z_m u a h))
    (lower_hi (reserve_le u hm (due_lower a h)) (z_i u a h))

theorem j_le : val (volume v f l).j ≤ t.J := by
  have hz := z_le u a h c
  have hp : 0 < 2 - t.Z := by linarith only [t.Z1]
  exact (ratio_lower hz (diff_upper two_eq.ge hz) hp).trans u.outer.near.le

theorem h_le : val (volume v f l).h ≤ t.H := by
  refine lower_hi (lower_hi a.h ?_) ((rise_K a c).trans t.KH.le)
  exact clip t.Hp.le (by
    have hh := addL (m_le u a h c) (j_le u a h c)
    change val ((volume v f l).m + (volume v f l).j) - val scale ≤ t.H
    rw [unit]
    linarith only [u.outer.sum,hh])

structure Late (p : Volume) (t : Layout) : Prop where
  K : val p.K ≤ t.K
  m : val p.m ≤ t.M
  z : val p.z ≤ t.Z
  j : val p.j ≤ t.J
  h : val p.h ≤ t.H

theorem late : Late (volume v f l) t :=
  ⟨rise_K a c,m_le u a h c,z_le u a h c,j_le u a h c,h_le u a h c⟩

theorem pass_volume : passVolume v (volume v f l) = true := by
  have hh := (reduced u a h).trans (sub_lt_self 1 (div_pos t.Np t.Ip))
  have hm := (small_x u a h).trans_le (mul_le_one₀ t.M1.le t.Zp.le t.Z1.le)
  simp only [passVolume,Bool.and_eq_true,and_assoc]
  exact ⟨below_one hh,below_one hm,below (z_le u a h c) t.Z1,fit (m_le u a h c) a.M⟩

end SPR.N9.SingleLate
end
