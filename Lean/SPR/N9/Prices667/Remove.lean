import SPR.N9.Prices667.Later

/-!
# The price left after dropping the lower even factor
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)
open Scalar

def onePrice := gap M.h M.j - gap M.d M.h +
  gap M.d M.q - gap M.j M.q + gap M.j M.n - gap M.d M.n

theorem remove : Real.log M.Yg + M.jointPrice < M.onePrice := by
  have ht := shorter M.gk M.kj
  have hs := later M.dg M.gk
  rw [Yg,Real.log_div (sub_pos.mpr M.dg).ne' (sub_pos.mpr M.gj).ne']
  unfold jointPrice onePrice
  unfold gap at *
  linarith only [ht,hs]

theorem remove_bound :
    Real.log M.Yg + Real.log (M.Z M.f) + Real.log (M.Z M.v) -
      Real.log (M.Z M.r) < M.onePrice := by
  linarith only [M.remove,M.initial_bound]

theorem slope_price : Real.log (3/4) < M.onePrice := by
  have hr := M.Z_pos M.rd
  have hf := M.Z_pos M.fd
  have hv := M.Z_pos M.vd
  have he := Real.log_lt_log (mul_pos (by norm_num) hr) M.combined
  rw [Real.log_mul (by norm_num) hr.ne',Real.log_mul M.Ygp.ne' (mul_pos hf hv).ne',
    Real.log_mul hf.ne' hv.ne'] at he
  linarith only [M.remove_bound,he]

theorem end_price : gap M.d M.n - gap M.a M.d < M.onePrice := by
  have hh : (M.n-M.d)/(M.d-M.a) < M.Yg*M.Z M.f := by
    have he : (M.n-M.d)/(M.d-M.a) < (M.g-M.d)/(M.d-M.f) := by
      rw [div_lt_div_iff₀ (sub_pos.mpr M.ad) (sub_pos.mpr M.fd),mul_comm (M.g-M.d)]
      exact M.last_distance
    have hp := div_pos (sub_pos.mpr M.dg) (sub_pos.mpr M.fd)
    linarith only [he,M.YZ M.fd,M.Ygp,mul_pos M.Ygp hp]
  have hz := Real.log_lt_log (div_pos (sub_pos.mpr (M.dg.trans M.gn)) (sub_pos.mpr M.ad)) hh
  rw [Real.log_div (sub_pos.mpr (M.dg.trans M.gn)).ne' (sub_pos.mpr M.ad).ne',
    Real.log_mul M.Ygp.ne' (M.Z_pos M.fd).ne'] at hz
  have hv := Real.log_lt_log (M.Z_pos M.rd) (M.Z_mono (M.rs.trans M.sv) M.vd)
  change gap M.d M.n - gap M.a M.d < _ at hz
  linarith only [M.remove_bound,hz,hv]

end
end SPR.N9.LastSeven.Face
