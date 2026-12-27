import SPR.N9.Finish66.Total

/-!
# Specialize the coordinates without suppressing either quartic
-/
namespace SPR.N9.Finish66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
open Short66 (z zY)
open Cap66 (k n₀ n₁ rate cut kp)
open Cross.Cone (N)
variable {G : Gaps} (S : Model G)

def point (G : Gaps) : Box ℝ := ⟨G.H,G.ℓ,G.δ,z G,charge G/G.ℓ⟩

theorem P (G : Gaps) : (point G).P = charge G := mul_div_cancel₀ _ G.lp.ne'

theorem Y (G : Gaps) : (point G).Y = G.Y := by
  norm_num [Box.Y,N,point]
  exact delta_Y G

theorem X (G : Gaps) : (point G).X = G.X := by
  rw [Box.X,Y,mul_comm]
  exact zY

theorem T (G : Gaps) : (point G).T = G.ℓ-charge G := by rw [Box.T,P];rfl

theorem W_eq (G : Gaps) : (point G).W = Power66.U G.ℓ := by
  norm_num [Box.W,Power66.U,N,point]

theorem V (G : Gaps) : (point G).V = 1+z G := by norm_num [point,Box.V,N]

theorem U (G : Gaps) : (point G).U = 2*(1-G.ℓ*turn G) := by
  norm_num [Box.U,N,point,turn_eq]
  ring

theorem D (G : Gaps) : (point G).D = 3*(k G-charge G) := by
  rw [Box.D,P]
  norm_num [point,k,N]
  ring

include S

theorem allowed : InBox (point G) :=
  ⟨⟨G.hp.le,by change G.H ≤ 5/7;linarith only [S.height]⟩,
    ⟨G.lp.le,(Power66.ell S).le⟩,⟨(Low66.dp G).le,(half S).le⟩,⟨Short66.zp.le,Short66.zu⟩,
    ⟨div_nonneg charge_nn G.lp.le,(div_le_one G.lp).mpr Cap66.more.le⟩⟩

theorem den : 0 < 1-G.ℓ*turn G :=
  sub_pos.mpr ((mul_lt_of_lt_one_right G.lp (Middle66.below S.toSystem)).trans G.l1)

end
end SPR.N9.Finish66
