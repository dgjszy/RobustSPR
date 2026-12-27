import SPR.N9.Plane.Data
import SPR.N9.Twin.Mate

/-!
# A common endpoint B and a distinct interior point in either order
-/
namespace SPR.N9.Plane
noncomputable section

open RatioCost Twin
/-- The shortened pair comes with the same analytic comparisons. -/
structure Link where
  P : Panel
  S : Twin.Segment
  joint : Joint P S
  t : ℝ
  order : S.x = P.B ∧ S.y = t ∨ S.x = t ∧ S.y = P.B

namespace Link
variable (U : Link)
theorem ht : U.P.H < U.t := by
  rcases U.order with h|h
  · exact (U.joint.left.trans U.S.xy).trans_eq h.2
  exact U.joint.left.trans_eq h.1
theorem td : U.t < U.P.D := by
  rcases U.order with h|h
  · exact h.2.symm.trans_lt U.joint.right
  exact h.1.symm.trans_lt (U.S.xy.trans U.joint.right)
theorem ne : U.P.B ≠ U.t := by
  rcases U.order with h|h
  · exact (h.1.symm.trans_lt (U.S.xy.trans_eq h.2)).ne
  exact (h.1.symm.trans_lt (U.S.xy.trans_eq h.2)).ne'
theorem hb : U.P.H < U.P.B := U.P.hg.trans U.P.gb
theorem bd : U.P.B < U.P.D := U.P.bf.trans U.P.fd
theorem δp : 0 < 1 + U.P.δ := add_pos one_pos U.P.dp
theorem βp : 0 < 1 + U.P.β := add_pos one_pos (U.P.dp.trans U.P.db)

/-- Distances used in the two slope bounds. -/
def data : Data where
  h := 1 - U.P.H
  b := 1 - U.P.B
  t := 1 - U.t
  a := 1 - U.P.D
  r := 1 - U.P.V
  z := U.P.σ - 1
  p := U.P.X - 1
  u := U.P.U - 1
  c := U.P.C - 1
  v := U.P.b - 1
  q := U.P.E - 1
  μ := 1 / (1 + U.P.δ)
  k := (1 + U.P.δ) / (1 + U.P.β)
  rp := sub_pos.mpr U.P.v1
  ra := sub_lt_sub_left U.P.dv _
  ab := sub_lt_sub_left U.bd _
  at' := sub_lt_sub_left U.td _
  bh := sub_lt_sub_left U.hb _
  th := sub_lt_sub_left U.ht _
  h1 := sub_lt_self _ U.P.hp
  bt := fun h => U.ne (sub_right_inj.mp h)
  zp := sub_pos.mpr U.P.s1
  zp' := sub_lt_sub_right U.P.sx _
  pu := sub_lt_sub_right U.P.xu _
  uc := sub_lt_sub_right U.P.uc _
  cv := sub_lt_sub_right U.P.cb _
  vq := sub_lt_sub_right U.P.be _
  mp := one_div_pos.mpr U.δp
  m1 := (div_lt_one U.δp).mpr (lt_add_of_pos_right _ U.P.dp)
  kp := div_pos U.δp U.βp
  k1 := (div_lt_one U.βp).mpr (add_lt_add_right U.P.db _)
end Link

end
end SPR.N9.Plane
