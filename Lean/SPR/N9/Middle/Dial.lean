import SPR.N9.Middle.Normalize

/-!
# The same endpoint governs the geometric factor and the toll
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Middle
variable (P : Data)

structure Dial (i j R : ℝ) : Prop where
  ip : 0 < i
  jp : 0 < j
  rp : 0 < R
  eq : R * j = P.h * i

theorem Window.dial {P : Data} {n d T : ℝ} (w : P.Window n d T) :
    P.Dial n d T := ⟨w.np,w.dp,w.span.pos,w.eq⟩
theorem dial_one : P.Dial 1 1 P.h := ⟨one_pos,one_pos,P.hp,rfl⟩

namespace Dial
variable {P : Data} {i j R : ℝ} (h : P.Dial i j R)
include h

theorem gp : 0 < g₁ P.mB P.mU i j :=
  pow_pos (add_pos (mul_pos P.mBp h.jp) (mul_pos P.mUp h.ip)) 2

theorem ratio :
    P.q / (R + P.q) * (P.mB * j + P.mU * i) = P.mB * j := by
  rw [div_mul_eq_mul_div,div_eq_iff (add_pos h.rp P.qp).ne']
  linear_combination i * P.mUq - P.mB * h.eq - i * P.mBh

theorem geo : g₀ P.x P.mB P.mU i j = P.mG R * g₁ P.mB P.mU i j := by
  norm_num only [g₀,g₁,Cross.Cone.N,Nat.cast_one]
  conv_rhs => rw [P.mG_alt h.rp,sub_mul,one_mul,mul_assoc,← mul_pow,h.ratio]

theorem toll :
    (P.mB * j + P.mU * i) * P.mB * (1 + P.mU * P.my) =
      P.mT R * (j * (P.mB + P.mU) ^ 2) := by
  have hq := P.qp
  have hh := P.hp
  rw [mT,mB,mU,my,P.mY]
  field_simp
  linear_combination -P.b ^ 2 * (P.q + P.b * P.h * P.Y) * h.eq
end Dial

end
end SPR.N9.Plane.Data
