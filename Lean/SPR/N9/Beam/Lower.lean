import SPR.N9.Beam.Scale

/-!
# The first input and the two exact region-three marks yield a single lower bound
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


def uplift := 1 + P.O * P.q / (P.lam + P.ω)
theorem uplift_pos : 0 < P.uplift :=
  add_pos one_pos (div_pos (mul_pos P.Op P.qp) (add_pos P.lp P.ωp))

theorem uplift_lt : P.uplift < (P.L.u - P.L.r) / (P.L.ξ - P.L.r) := by
  have hm : P.lam + P.ω = (1 - P.O * P.S) / P.S := by
    rw [eq_div_iff P.Sp.ne',add_mul,P.lS,ω]
    ring
  have hp : 0 < 1 - P.O * P.S :=
    sub_pos.mpr ((mul_lt_of_lt_one_right P.Op P.S1).trans (P.Op'.trans P.p1))
  have he : P.uplift = (1 - P.O * P.X) / (1 - P.O * P.S) := by
    rw [uplift,hm,q]
    have hs := P.Sp
    field_simp
    ring
  refine he.trans_lt ((show (1 - P.O * P.X) / (1 - P.O * P.S) =
    P.L.ξ * (P.L.s - P.L.r) / (P.L.s * (P.L.ξ - P.L.r)) from ?_).trans_lt ?_)
  · have ha := P.L.ap
    have hr := sub_pos.mpr P.L.rs
    have hx := sub_pos.mpr P.L.rξ
    have hg := sub_pos.mpr P.L.ra
    have hs := P.L.sp
    rw [S,X,(eq_div_iff (mul_pos ha hr).ne').mpr (P.origin P.L.rs),
      (eq_div_iff (mul_pos ha hx).ne').mpr (P.origin P.L.rξ)]
    field_simp
  · have hx := sub_pos.mpr P.L.rξ
    have hs := P.L.sp
    field_simp
    exact mul_lt_mul P.L.ξs (sub_lt_sub_right P.L.su _).le (sub_pos.mpr P.L.rs) hs.le

theorem multiplier :
    P.radix * (1 - P.U) * (P.Z * ((P.L.u - P.L.r) / (P.L.ξ - P.L.r)) / (1 - P.p)) =
      (P.L.v - P.L.u) * ((P.L.c - P.L.a) / (P.L.s - P.L.a)) := by
  have hv := P.gap P.L.ru P.L.rv
  rw [P.loc_v] at hv
  have hw := P.linear P.L.rv
  rw [P.loc_v,mul_one] at hw
  have h₁ := P.pp
  have h₂ := sub_pos.mpr P.L.rc
  have h₃ := sub_pos.mpr P.L.rs
  have h₄ := sub_pos.mpr P.L.ru
  have h₅ := sub_pos.mpr P.L.rv
  have h₆ := sub_pos.mpr P.L.rξ
  have h₇ := sub_pos.mpr P.L.ra
  have he : 1 - P.U = (P.L.v - P.L.u) * (P.L.a - P.L.r) /
      (P.p * (P.L.u - P.L.r) * (P.L.v - P.L.r)) := by
    rw [eq_div_iff (mul_pos (mul_pos h₁ h₄) h₅).ne']
    convert hv using 1
    unfold U
    ring
  rw [radix,he,Z,C,S,loc,loc,(eq_div_iff h₅.ne').mpr hw]
  have h₈ := sub_pos.mpr P.L.as
  field_simp

theorem lower :
    (1 - P.U) * (P.Z * P.uplift / (1 - P.p)) < P.readAt 1 - P.readAt P.U := by
  have h := P.diff
  rw [← P.multiplier,P.read _ P.L.sv P.vB,P.read _ P.L.su (P.L.uv.trans P.vB),
    P.loc_v,← mul_sub,mul_assoc] at h
  have ht := lt_of_mul_lt_mul_left h P.radix_pos.le
  exact lt_trans (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left P.uplift_lt P.Zp) (sub_pos.mpr P.p1)) (sub_pos.mpr P.U1)) ht

end View

end
end SPR.N9.Beam

