import SPR.N9.Plane.Near
import SPR.N9.Plane.Rate

/-!
# Both sides of the middle interval and a common substitution
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

theorem cost_eq : P.cost * P.η = P.G * (P.q - P.p) * P.Γ := by
  rw [cost,η,G,← P.lam_eq]
  have hi := add_pos one_pos P.pp
  have hj := add_pos one_pos P.qp
  field_simp

theorem lam_one : P.lam < 1 := by
  rw [lam,div_lt_one (add_pos one_pos P.qp)]
  linarith only [P.pp]

theorem cost_one : P.cost < P.Γ * P.T₁ := by
  rw [cost,mul_comm P.Γ]
  apply mul_lt_mul_of_pos_right _ P.Γp
  unfold T₁
  linarith only [mul_pos (sub_pos.mpr P.lam_one) (add_pos P.pp P.Lp)]

namespace Tests
variable {P} (g : P.Tests)
include g

theorem bridge_low : P.cost * P.η * (1 - P.z / P.p) < P.c - P.p := by
  rw [P.cost_eq,mul_right_comm _ P.Γ]
  exact (mul_lt_mul_of_pos_right g.near P.Γp).trans
    (by rw [mul_assoc]; exact mul_lt_of_lt_one_right (sub_pos.mpr P.pc) g.below)

theorem bridge_high : P.c - P.p < P.V * (P.z + P.L) := by
  have ht := g.v
  rw [mul_assoc (P.v - P.c)] at ht
  have he := ht.trans (mul_lt_mul_of_pos_left g.above (sub_pos.mpr P.cv))
  rw [V,div_mul_eq_mul_div,lt_div_iff₀ (add_pos P.vp P.Lp)]
  linarith only [he]

theorem bridge : P.η * P.T * (1 - P.z / P.p) < P.z + P.L := by
  have h := mul_pos P.ηp (sub_pos.mpr ((div_lt_one P.pp).mpr P.zp'))
  apply lt_of_mul_lt_mul_left _ P.Vp.le
  rw [mul_comm P.η,mul_assoc P.T,← mul_assoc]
  exact (mul_lt_mul_of_pos_right g.VT h).trans
    (by rw [← mul_assoc]; exact g.bridge_low.trans g.bridge_high)

theorem line : P.c < P.p + P.cost / P.T * (P.z + P.L) := by
  rw [← sub_lt_iff_lt_add']
  exact g.bridge_high.trans (mul_lt_mul_of_pos_right ((lt_div_iff₀ P.Tp).mpr g.VT)
    (add_pos P.zp P.Lp))

theorem z_lower : P.p * (P.η * P.T - P.L) / (P.p + P.η * P.T) < P.z := by
  rw [div_lt_iff₀ (add_pos P.pp (mul_pos P.ηp P.Tp))]
  have h := g.bridge
  rw [one_sub_div P.pp.ne',← mul_div_assoc,div_lt_iff₀ P.pp] at h
  linarith only [h]
end Tests
end Data

end
end SPR.N9.Plane
