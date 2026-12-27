import SPR.N9.Power66.Values

/-!
# Recover a uniform inequality for each ordinary power
-/
namespace SPR.N9.Power66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Set Low66 Cross.Cone
variable {G : Gaps} (S : Model G)

theorem y_num (G : Gaps) :
    G.H*(D G-coord G*(1-G.ℓ*G.H)) = D G*G.Y := by
  rw [inverse,←delta_Y G]
  ring

theorem cost_num (G : Gaps) (j : ℕ) :
    (5*(G.H*U G.ℓ-G.ℓ*(1-G.H))+(2-(j:ℝ))*5*((1-G.H)*U G.ℓ)*(1-time G)-
        3*((1-G.H)*U G.ℓ)*time G)*D G-
      5*(coord G*(1-G.ℓ*G.H))*(1-time G)*(1-G.H)*(1-G.ℓ) =
    5*((1-G.H)*U G.ℓ)*D G*cash G j := by
  rw [inverse,cash,A,C,r]
  have h₁ := sub_pos.mpr G.h1
  have h₂ := sub_pos.mpr G.l1
  have h₃ := two G
  unfold U
  field_simp

def scale (G : Gaps) := 10*(1-G.ℓ)*((1-G.H)*U G.ℓ)*D G^4

theorem scale_pos (G : Gaps) : 0 < scale G := mul_pos
  (mul_pos (mul_pos (by norm_num) (sub_pos.mpr G.l1)) (mul_pos (sub_pos.mpr G.h1) (up G)))
  (pow_pos (dp G) 4)

theorem restore (G : Gaps) (big : Bool) (j : ℕ) (hj : j ≤ 4) :
    clear big j G.H G.ℓ (coord G) (time G) =
      scale G*(v G^j*t₀ G-2*(1-G.Y)*ceiling big G.ℓ*G.Y*v G*cash G j) := by
  simp only [clear,N,Nat.cast_one,Nat.cast_ofNat]
  have hx : 2-G.ℓ*G.H = D G := rfl
  have hu : (1-G.ℓ)*(2-G.ℓ) = U G.ℓ := rfl
  rw [hx,hu,y_num,cost_num]
  rw [show D G*G.Y*(1-time G)+D G*time G = D G*v G by unfold v;ring]
  rw [mul_pow,mul_assoc _ (_*v G^j),mul_right_comm (D G^j),←pow_add,Nat.add_sub_of_le hj]
  have h := sub_pos.mpr G.l1
  unfold t₀ scale ceiling
  field_simp
  ring

include S in
theorem max_rate (big : Bool) (hf : Menu66.Fits big G.ℓ) (j : ℕ) (hj : j ≤ 4) :
    2*(1-G.Y)*ceiling big G.ℓ*G.Y*v G*cash G j ≤ v G^j*t₀ G := by
  have he := checked big j hj G.hp S.height G.lp G.l1 hf (input S)
    ⟨(time_pos G).le,(time_one G).le⟩
  rw [restore G big j hj] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (scale_pos G))

end
end SPR.N9.Power66
