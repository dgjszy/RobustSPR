import SPR.N9.Short66.Order
import SPR.N9.Twin66.Early

/-!
# The true width cost dominates the box lower bound
-/
namespace SPR.N9.Short66
noncomputable section

open Twin66 Twin66.Gaps
variable {G : Gaps} (D : Coeffs G)

def z (G : Gaps) := G.X/G.Y
def targetY (G : Gaps) := root (z G)*G.Y

theorem zp : 0 < z G := div_pos G.xp G.yp
theorem zu : z G ≤ 1 := (div_le_one G.yp).mpr G.xy.le

theorem zY : z G * G.Y = G.X := div_mul_cancel₀ _ G.yp.ne'

theorem initial : G.Y ≤ targetY G := le_mul_of_one_le_left G.yp.le (root_one zp)

include D

theorem early_bound : G.e < z G*G.Y/(1+z G) := by
  have he := early D
  rw [zY,lt_div_iff₀ (add_pos one_pos zp)]
  apply lt_of_mul_lt_mul_right _ G.yp.le
  linarith only [he,mul_pos G.ep G.dp,congrArg (fun a => G.e*a) (zY (G := G))]

theorem below : targetY G < G.R := by
  have he := early_bound D
  have h₁ : targetY G = G.Y+G.X-z G*G.Y/(1+z G) := by
    unfold targetY root
    have hh := add_pos one_pos (zp (G := G))
    rw [← zY (G := G)]
    field_simp
    ring
  rw [h₁]
  linarith only [floor D,he]

theorem lt_one : targetY G < 1 := (below D).trans ((Ro D).trans G.op)

theorem bounded : G.ℓ*G.Y*root (z G) ≤ 1 := by
  rw [mul_assoc,mul_comm G.Y]
  exact (mul_le_of_le_one_left (G.yp.trans_le initial).le G.l1.le).trans (lt_one D).le

end
end SPR.N9.Short66
