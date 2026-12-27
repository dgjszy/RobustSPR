import SPR.N8.Projection445.EndProduct

/-!
# Upper bound for the last residual using the two true odd poles
-/

namespace SPR.N8.Projection445

noncomputable section

open Scale44 Shared44

namespace Profile

variable (P : Profile)

/-- Terminal ratio with both true poles retained, denoted by M Z in the
physical coordinates. -/
def Z₁ := P.dist * P.tail / ((P.M - P.κ) * (P.M - P.G.J)) ^ 2

def adjust := P.G.i + (1 - P.G.i) * P.M
def late := P.Z₁ * P.adjust / (1 + P.r * P.dist)

theorem JM : P.G.J < P.M := P.Jn.trans P.nM
theorem κM : P.κ < P.M := P.κJ.trans P.JM
theorem tM : P.G.t < P.M := P.tκ.trans P.κM

theorem lip : 0 < 1 - P.G.p * P.M :=
  sub_pos.mpr ((mul_lt_of_lt_one_right P.G.pp P.M1).trans P.G.p1)

theorem anchor_pos : 0 < P.anchor :=
  mul_pos (mul_pos P.lip (add_pos zero_lt_one (div_pos P.Mp P.G.Up)))
    (add_pos zero_lt_one (mul_pos (div_pos (sub_pos.mpr P.G.i1) P.G.ip) P.Mp))

theorem Z₁_nn : 0 ≤ P.Z₁ := by
  have hk : P.realK < P.M :=
    one_div_lt_one_div_of_lt (add_pos zero_lt_one P.G.lp)
      (add_lt_add_right ((P.G.lj.trans (Shape.jp P.G)).trans P.G.yK) _)
  have hn : P.realN ≤ P.M :=
    one_div_le_one_div_of_le (add_pos zero_lt_one P.G.lp) (add_le_add_right P.G.lN _)
  have ht : 0 ≤ P.tail :=
    mul_nonneg (mul_nonneg (mul_pos (sub_pos.mpr P.tM) (sub_pos.mpr P.nM)).le
      (sub_nonneg.mpr hk.le)) (sub_nonneg.mpr hn)
  exact div_nonneg (mul_nonneg P.dist_pos.le ht) (sq_nonneg _)

theorem sep_pos : 0 < ((P.M - P.κ) * (P.M - P.G.J)) ^ 2 :=
  sq_pos_of_pos (mul_pos (sub_pos.mpr P.κM) (sub_pos.mpr P.JM))

theorem adjust_pos : 0 < P.adjust := add_pos P.G.ip (mul_pos (sub_pos.mpr P.G.i1) P.Mp)
theorem den_pos : 0 < 1 + P.r * P.dist := add_pos zero_lt_one (mul_pos P.rpos P.dist_pos)
theorem late_nn : 0 ≤ P.late :=
  div_nonneg (mul_nonneg P.Z₁_nn P.adjust_pos.le) P.den_pos.le

theorem den_eq : P.G.s * (1 - P.G.p * P.M) = 1 + P.r * P.dist := by
  rw [P.base, dist]
  have h := P.G.sp
  field_simp
  unfold r
  ring

theorem anchor_scale :
    P.anchor * (P.G.i * P.G.U) =
    (1 - P.G.p * P.M) * (P.M + P.G.U) * P.adjust := by
  unfold anchor adjust
  have hi := P.G.ip
  have hu := P.G.Up
  field_simp
  ring

theorem balance :
    P.offset ^ 2 * P.residual =
    P.lam₀ * P.late * (P.M + P.G.U) * (P.scale * (1 - P.G.p * P.M)) ^ 2 := by
  have h₁ := P.balanced
  have h₂ := div_mul_cancel₀ (P.dist * P.tail) P.sep_pos.ne'
  change P.Z₁ * _ = _ at h₂
  apply mul_left_cancel₀ P.sep_pos.ne'
  rw [← mul_assoc, h₁]
  calc
    _ = (P.anchor * (P.G.i * P.G.U)) * (P.dist * P.tail) *
        (P.lam₀ / P.G.s * P.scale ^ 2) := by ring
    _ = _ := by
      rw [P.anchor_scale, ← h₂, late, ← P.den_eq]
      have hm := P.lip
      have hs := P.G.sp
      field_simp

/-- This upper bound holds with a positive first contact. -/
theorem terminal : P.residual ≤ P.lam₀ * P.late * (P.M + P.G.U) := by
  have hh : P.scale * (1 - P.G.p * P.M) < P.offset := by
    have he : P.scale * P.G.p = 1 - P.G.Δ := div_mul_cancel₀ _ P.G.pp.ne'
    rw [offset, mul_sub, ← mul_assoc, he, mul_one]
    exact sub_lt_sub_right P.scale_lt _
  have hp := mul_pos P.scale_pos P.lip
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (hp.trans hh))
  rw [P.balance, mul_comm (P.offset ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hh.le 2)
    (mul_nonneg (mul_nonneg P.lamp.le P.late_nn) (add_pos P.Mp P.G.Up).le)

end Profile

end
end SPR.N8.Projection445
