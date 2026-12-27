import SPR.N9.FourthPair.Root

/-!
# Transport of the charge from the root to the second contact
-/

namespace SPR.N9.FourthPair

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 SPR.N8.Shared44.Shape

namespace Tail

variable {G : Geometry} (Q : Tail G)

variable (A : Q.Readings)
include A

theorem lower :
    multiplier G * ((1 + G.b * G.K) * (1 + G.b * G.N) * (1 + G.b * Q.o)) < Q.Z (-G.b) := by
  have hm := Q.mass A
  have hy := add_pos zero_lt_one G.yp
  have hx := add_pos zero_lt_one G.xp
  have ht := sub_pos.mpr G.D1
  have h₁ := add_pos zero_lt_one (mul_pos G.bp G.xp)
  have h₂ := add_pos zero_lt_one (mul_pos G.bp G.yp)
  have h₃ := sub_pos.mpr ((mul_lt_of_lt_one_right G.bp G.D1).trans G.b1)
  let M := ((1 + G.b * G.x) * (1 + G.b * G.y)) ^ 2 * (1 - G.b * G.Δ) ^ 2
  have he : 0 < M := mul_pos (sq_pos_of_pos (mul_pos h₁ h₂)) (sq_pos_of_pos h₃)
  have hp := mul_pos (mul_pos (add_pos zero_lt_one G.jp) (add_pos zero_lt_one Q.zp))
    (add_pos zero_lt_one Q.op)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (reserve G) (add_pos zero_lt_one (mul_pos G.bp Q.op)).le)
    (mult_pos G).le) ?_
  apply lt_of_mul_lt_mul_left _ hp.le
  calc
    _ = (G.p * ratio G * (1 + G.d) * (1 + G.j) * (1 + G.K) * (1 + G.N) * ((1 + Q.ζ) * (1 + Q.o)))*
        (ratioX G * G.l₀ * shift G) ^ 2 * (1 + G.b * Q.o) := by
      unfold multiplier
      ring
    _ = M * ((1 + G.b * Q.o) * Q.f (-1)) := by
      rw [← hm,lp]
      unfold M ratioX shift
      field_simp
    _ < M * ((1 + G.j) * (1 + Q.ζ) * (1 + Q.o) * Q.f (-G.b)) :=
      mul_lt_mul_of_pos_left Q.at_node he
    _ = _ := by unfold Z M; ring

end Tail

end
end SPR.N9.FourthPair

