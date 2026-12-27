import SPR.N9.Twin66.Extract

/-!
# Two physical readings force the sign of the correction
-/
namespace SPR.N9.Twin66
noncomputable section

namespace Gaps
variable {G : Gaps} (D : Coeffs G)

theorem dv (G : Gaps) : G.d < G.V := G.db.trans (G.bA.trans G.AV)

include D

theorem monotone {x y : ℝ} (hx : 0 ≤ G.V+x) (hxy : x ≤ y) : G.width x ≤ G.width y := by
  rw [D.expansion,D.expansion]
  have hh := add_le_add_right hxy G.V
  have he {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hh n) hc
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hh D.h₁)) (he D.h₂ 2)) (he D.h₃ 3)) (he G.Bp 4)

/-- The low-to-high comparison uses the two real contacts u and v. -/
theorem early : G.e*(G.X+G.Y+G.d) < G.X*G.Y := by
  have h := monotone D (x := -G.d) (y := 0)
    (by linarith only [G.dv]) (neg_nonpos.mpr G.dp.le)
  have hh : G.e*(G.X+G.d)*(G.Y+G.d) <
      G.e*(G.X+G.d)*(G.Y+G.d)*(1+G.i*G.d) :=
    lt_mul_of_one_lt_right (mul_pos (mul_pos G.ep (add_pos G.xp G.dp))
      (add_pos G.yp G.dp)) (lt_add_of_pos_right _ (mul_pos G.ip G.dp))
  apply lt_of_mul_lt_mul_left _ G.dp.le
  unfold width at h
  unfold e at hh ⊢
  linarith only [h,hh]

theorem ex : G.e < G.X := by
  apply lt_of_mul_lt_mul_right _ G.yp.le
  linarith only [early D,mul_pos G.ep (add_pos G.xp G.dp)]

theorem small : 2*G.e < G.Y := by
  apply lt_of_mul_lt_mul_right _ G.xp.le
  linarith only [early D,mul_pos G.ep (add_pos (sub_pos.mpr G.xy) G.dp)]

end Gaps

end
end SPR.N9.Twin66
