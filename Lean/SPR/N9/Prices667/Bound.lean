import SPR.N9.Prices667.Parameters

/-!
# Applying the concentration estimate to the sixth derivative and the last root
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)
open Scalar

theorem before_first : phi M.Yg (M.Z M.r) < 2*M.Dg/(1+2*M.Dg) := by
  have hd := sub_pos.mpr M.ad
  have hg := sub_pos.mpr M.dg
  have ht := add_pos zero_lt_one (mul_pos (by norm_num : (0 : ℝ) < 2) M.Dgp)
  rw [M.phi_Z M.rd,div_lt_div_iff₀ (sub_pos.mpr (M.rd.trans M.dg)) ht]
  unfold Dg
  field_simp
  linarith only [M.twice_r,M.id']

theorem last_distance :
    (M.n-M.d)*(M.d-M.f) < (M.d-M.a)*(M.g-M.d) := by
  have hf := M.iA.trans M.Af
  have hn := M.dg.trans M.gn
  linarith only [M.last_ratio,mul_pos (sub_pos.mpr hf) (sub_pos.mpr hn)]

theorem last_node :
    M.Dg*(1+M.Qg)*(1+M.Yg) < M.Qg*(M.Yg*M.Z M.f-M.Yg) := by
  rw [M.YZ M.fd,mul_left_comm M.Qg,mul_comm (1+M.Yg)]
  apply mul_lt_mul_of_pos_right _ (add_pos zero_lt_one M.Ygp)
  have hd := sub_pos.mpr M.ad
  have hg := sub_pos.mpr M.dg
  have hq := sub_pos.mpr M.gq
  have hf := sub_pos.mpr M.fd
  unfold Dg Qg
  field_simp
  linarith only [M.last_distance,mul_pos (sub_pos.mpr M.qn) hf]

theorem node_slope :
    1/(1+M.Dg)-M.Yg+M.Qg < 2*(phi M.Yg (M.Z M.f)+phi M.Yg (M.Z M.v)) := by
  have he : 1/(1+M.Dg) = (M.d-M.a)/(M.g-M.a) := by
    rw [div_eq_div_iff (add_pos zero_lt_one M.Dgp).ne' (sub_pos.mpr M.ag).ne']
    unfold Dg
    have hd := sub_pos.mpr M.ad
    field_simp
    ring
  rw [M.phi_Z M.fd,M.phi_Z M.vd,he]
  unfold Yg Qg
  have hh := mul_lt_mul_of_pos_left M.sixth_slope (sub_pos.mpr M.dg)
  have hg := (sub_pos.mpr M.dg).ne'
  rw [mul_one_div_cancel hg] at hh
  have hu := div_self (sub_pos.mpr M.ag).ne'
  simp only [div_eq_mul_inv] at *
  linarith only [hu,hh]

theorem combined :
    3/4*M.Z M.r < M.Yg*(M.Z M.f*M.Z M.v) :=
  Scalar.bound M.Qgp M.PY M.Dgp (M.Z_pos M.rd) (M.Z_mono (M.rs.trans M.sv) M.vd)
    (M.Z_mono M.vf M.fd) (M.Z_gt M.fd) M.before_first M.last_node M.node_slope

end
end SPR.N9.LastSeven.Face
