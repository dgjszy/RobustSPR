import SPR.N9.Concentrate.Bound

/-!
# Four dimensionless ratios on the original representative
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)
open Scalar

def Dg := (M.g-M.d)/(M.d-M.a)
def Yg := (M.g-M.d)/(M.j-M.g)
def Qg := (M.g-M.d)/(M.q-M.g)
def Z (t : ℝ) := (M.j-t)/(M.d-t)

theorem jq : M.j < M.q := M.jy.trans M.yq
theorem rd : M.r < M.d := M.rb.trans (M.bv.trans M.vd)

theorem Dgp : 0 < M.Dg := div_pos (sub_pos.mpr M.dg) (sub_pos.mpr M.ad)
theorem Ygp : 0 < M.Yg := div_pos (sub_pos.mpr M.dg) (sub_pos.mpr M.gj)
theorem Qgp : 0 < M.Qg := div_pos (sub_pos.mpr M.dg) (sub_pos.mpr M.gq)
theorem PY : M.Qg < M.Yg :=
  div_lt_div_of_pos_left (sub_pos.mpr M.dg) (sub_pos.mpr M.gj) (sub_lt_sub_right M.jq M.g)

theorem Z_gt {t : ℝ} (ht : t < M.d) : 1 < M.Z t := by
  rw [Z,lt_div_iff₀ (sub_pos.mpr ht),one_mul]
  exact sub_lt_sub_right M.dj _

theorem Z_pos {t : ℝ} (ht : t < M.d) : 0 < M.Z t := zero_lt_one.trans (M.Z_gt ht)

theorem Z_mono {t t' : ℝ} (h : t < t') (ht : t' < M.d) : M.Z t < M.Z t' := by
  rw [Z,Z,div_lt_div_iff₀ (sub_pos.mpr (h.trans ht)) (sub_pos.mpr ht)]
  linarith only [mul_pos (sub_pos.mpr M.dj) (sub_pos.mpr h)]

theorem phi_Z {t : ℝ} (ht : t < M.d) :
    phi M.Yg (M.Z t) = (M.g-M.d)/(M.g-t) := by
  have hg := sub_pos.mpr (ht.trans M.dg)
  have hd := sub_pos.mpr ht
  have hj := sub_pos.mpr M.gj
  have hy := add_pos zero_lt_one (mul_pos M.Ygp (M.Z_pos ht))
  rw [phi,div_eq_div_iff hy.ne' hg.ne']
  unfold Yg Z
  field_simp
  ring

theorem YZ {t : ℝ} (ht : t < M.d) :
    M.Yg * M.Z t - M.Yg = (1+M.Yg)*((M.g-M.d)/(M.d-t)) := by
  have hd := sub_pos.mpr ht
  have hj := sub_pos.mpr M.gj
  unfold Yg Z
  field_simp
  ring

end
end SPR.N9.LastSeven.Face
