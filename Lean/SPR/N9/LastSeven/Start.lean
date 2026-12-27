import SPR.N9.LastSeven.Early

/-!
# Strict comparison at the actual first contact including frequency zero
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
variable (M : Face)

theorem mono_width (e : Bool) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    (M.D.W e).eval x ≤ (M.D.W e).eval y := by
  rw [eval_eq_sum_range,eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx hy i) (M.widths e i)

theorem aη : M.a < M.η := M.ab.trans (M.bρ.trans M.ρη)
theorem aξ : M.a < M.ξ := M.aη.trans M.ηξ
theorem aA : M.a < M.A := M.aξ.trans (M.ξπ.trans (M.πi.trans M.iA))
theorem aN : M.a < M.N := M.ay.trans M.yN
theorem aW : M.a < M.W := M.aq.trans (M.qn.trans M.nW)

def price (t : ℝ) := (M.A-t)*(M.N-t)*(M.W-t)

theorem higher {t : ℝ} (ht : t < M.A) (ht' : t < M.N) (ht'' : t < M.W) :
    0 < M.price t := mul_pos (mul_pos (sub_pos.mpr ht) (sub_pos.mpr ht')) (sub_pos.mpr ht'')

theorem hh (t : ℝ) : (M.H true).eval t = (M.ξ-t)*M.price t := by
  rw [M.H_high,price]
  ring

theorem discount : (M.η-M.a)*M.price M.a < (M.H false).eval M.a := by
  have h := M.mono_width true M.init M.aη.le
  change (M.H true-M.H false).eval M.a ≤ (M.H true-M.H false).eval M.η at h
  rw [eval_sub,eval_sub,M.hh,M.hh,M.H_low M.η,sub_self,zero_mul,zero_mul,zero_mul] at h
  have hw := M.ηu.trans (M.uq.trans (M.qn.trans M.nW))
  have hn := M.ηu.trans (M.uy.trans M.yN)
  have ha := M.ηξ.trans (M.ξπ.trans (M.πi.trans M.iA))
  have hf : M.price M.η < M.price M.a := by
    exact mul_lt_mul_of_pos (mul_lt_mul_of_pos (sub_lt_sub_left M.aη _)
      (sub_lt_sub_left M.aη _) (sub_pos.mpr ha) (sub_pos.mpr M.aN))
      (sub_lt_sub_left M.aη _) (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hn)) (sub_pos.mpr M.aW)
  linarith only [h,mul_pos (sub_pos.mpr M.ηξ) (sub_pos.mpr hf)]

end
end SPR.N9.LastSeven.Face
