import SPR.N9.Rebate.Central

/-!
# The retained difference of the two low weak reciprocals
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

theorem sc_gain :
    L.ptr L.c - L.ptr L.s < (L.x L.s - L.x L.b) / (L.x L.s * L.x L.ξ) := by
  have h := L.cut_bound
  rw [L.cut_eq L.bs L.sq,L.cut_eq L.bπ L.πq,
    L.cut_eq L.bc (L.cu.trans (L.uξ.trans L.ξq)),mul_mul_mul_comm,
    mul_assoc _ (L.cut L.q)] at h
  have hh := lt_of_mul_lt_mul_right h (mul_pos (L.cut_pos L.bq) (L.cut_pos L.bq)).le
  have hc := L.xbp.trans L.xbc
  have hs := L.xξp.trans L.xξs
  have hp := L.xξp.trans L.xξπ
  have hk : L.x L.s * L.x L.π / L.x L.c < L.x L.s + L.x L.π - L.x L.b := by
    rw [div_lt_iff₀ hc]
    apply lt_of_mul_lt_mul_left _ L.xbp.le
    field_simp at hh
    linarith only [hh]
  unfold ptr
  have k := div_lt_div_of_pos_left (sub_pos.mpr (L.xbξ.trans L.xξs))
    (mul_pos hs L.xξp) (mul_lt_mul_of_pos_left L.xξπ hs)
  refine lt_trans ?_ k
  field_simp at hk ⊢
  linarith only [hk]

theorem sZ : L.x L.s < L.x L.b + L.Z := by linarith only [L.pair_sum,L.xξπ]
theorem πZ : L.x L.π < L.x L.b + L.Z := by linarith only [L.pair_sum,L.xξs]

theorem low_high : 1 < L.ptr L.s := (one_lt_div (L.xξp.trans L.xξs)).mpr L.xs1
theorem low_order : L.ptr L.s < L.ptr L.c :=
  one_div_lt_one_div_of_lt (L.xbp.trans L.xbc) (L.xcξ.trans L.xξs)

theorem at_bound {T : ℝ} (hp : 0 < T) (ht : T ≤ 1) :
    (L.ptr L.c - L.ptr L.s) / (L.ptr L.c - T) <
    L.Z / (L.Z + (1 - T * (L.x L.b + L.Z)) * L.x L.ξ) := by
  have hs := L.xξp.trans L.xξs
  have hz : L.x L.b + L.Z < 1 := by linarith only [L.Z_small]
  have hi := sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_right ht
    (add_pos L.xbp L.Z_pos).le hz)
  have hb := sub_pos.mpr ((ht.trans_lt L.low_high).trans L.low_order)
  have em : (L.ptr L.c - L.ptr L.s) * L.x L.s * L.x L.ξ < L.Z := by
    rw [mul_assoc]
    exact ((lt_div_iff₀ (mul_pos hs L.xξp)).mp L.sc_gain).trans (by linarith only [L.sZ])
  have ep : 1 - T * (L.x L.b + L.Z) < (L.ptr L.s - T) * L.x L.s := by
    rw [ptr,sub_mul,one_div_mul_cancel hs.ne']
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left L.sZ hp) _
  rw [div_lt_div_iff₀ hb (add_pos L.Z_pos (mul_pos hi L.xξp))]
  apply lt_of_mul_lt_mul_right _ hs.le
  linarith only [mul_lt_mul_of_pos_left em hi,
    mul_lt_mul_of_pos_right ep L.Z_pos]

end
end SPR.N9.Residues.Row
