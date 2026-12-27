import SPR.N8.Shared44.Mean
import SPR.N8.Shared44.Root

/-!
# Transport the reading at the root to the second actual contact
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

namespace Shape

variable {G : Geometry} (Q : Shape G)

def multiplier (G : Geometry) := G.p*ratio G*(1+G.d)*shift G^2*ratioX G^2*G.l₀

theorem mult_pos (G : Geometry) : 0 < multiplier G :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos G.pp (rp G))
    (add_pos zero_lt_one G.dp)) (sq_pos_of_pos (shift_pos G))) (sq_pos_of_pos (x_pos G))) G.lp'

theorem keep (G : Geometry) :
    G.D * ((1 + G.b * G.K) * (1 + G.b * G.N)) ≤
      ((1 + G.j) * ratioZ G ^ 2) * ((1 + G.K) * (1 + G.N) * G.l₀) :=
  mul_le_mul (truncate_bound G) (reserve G)
    (mul_pos (add_pos zero_lt_one (mul_pos G.bp G.Kp))
      (add_pos zero_lt_one (mul_pos G.bp G.Np))).le
    (mul_nonneg (add_pos zero_lt_one G.jp).le (sq_nonneg _))

variable [T : Q.Tight]
include T

theorem lower (A : Q.Readings) :
    multiplier G * (G.D * ((1 + G.b * G.K) * (1 + G.b * G.N))) < Q.Z (-G.b) := by
  have hm := Q.mass A
  have hy := add_pos zero_lt_one G.yp
  have hx := add_pos zero_lt_one G.xp
  have ht := sub_pos.mpr G.D1
  have hz := add_pos zero_lt_one (cap_pos G.jp G.yp)
  have h₁ := add_pos zero_lt_one (mul_pos G.bp G.xp)
  have h₂ := add_pos zero_lt_one (mul_pos G.bp G.yp)
  have h₃ := sub_pos.mpr ((mul_lt_of_lt_one_right G.bp G.D1).trans G.b1)
  let M := ((1+G.b*G.x)*(1+G.b*G.y))^2*(1-G.b*G.Δ)^2
  have he : 0 < M := mul_pos (sq_pos_of_pos (mul_pos h₁ h₂)) (sq_pos_of_pos h₃)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (keep G) (mult_pos G).le) ?_
  calc
    _ = (G.p*ratio G*(1+G.d)*(1+G.j)*(1+G.K)*(1+G.N))*
        (ratioX G*G.l₀*shift G*ratioZ G)^2 := by
      unfold multiplier
      ring
    _ = M*(ratioZ G^2*Q.f (-1)) := by
      rw [← hm,lp]
      unfold M ratioX shift
      field_simp
    _ < M*Q.f (-G.b) := by
      apply mul_lt_mul_of_pos_left _ he
      rw [ratioZ,div_pow,div_mul_eq_mul_div,div_lt_iff₀ (sq_pos_of_pos hz),mul_comm (Q.f _)]
      exact Q.compare_neg
    _ = _ := by unfold Z M; ring

end Shape

end
end SPR.N8.Shared44
