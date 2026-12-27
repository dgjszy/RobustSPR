import SPR.N9.Finish66.Center

/-!
# Identify all three polynomial coefficients with their physical readings
-/
namespace SPR.N9.Finish66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
open Short66 (z zY)
open Cap66 (k n₀ n₁ rate cut kp)
open Cross.Cone (N)
variable {G : Gaps} (S : Model G)

theorem first (G : Gaps) : (point G).q₂ = factor G*leading G := by
  rw [Box.q₂,U,V,P]
  norm_num [N,factor,leading,k,point]
  ring

theorem second (G : Gaps) : (point G).q₁ = factor G*linear G := by
  rw [Box.q₁,U,V,T,P,X,Y]
  norm_num [N,factor,linear,increment,k,point]
  have := zp G
  field_simp
  ring

include S

theorem third : (point G).q₀ = factor G*constantTerm G := by
  rw [Box.q₀,U,V,T,X]
  norm_num [N,point,constantTerm,factor,bonus]
  have := den S
  have := zp G
  rw [show G.H*(2+G.δ) = 2*turn G by rw [turn_eq];ring]
  field_simp
  ring

theorem factor_pos : 0 < factor G :=
  mul_pos (mul_pos (by norm_num) (den S)) (sq_pos_of_pos (zp G))

theorem raw_center :
    (point G).q₂*G.R^2 < (point G).q₁*G.R+(point G).q₀ := by
  rw [first,second,third S]
  linarith only [mul_lt_mul_of_pos_left (center S) (factor_pos S)]

end
end SPR.N9.Finish66
