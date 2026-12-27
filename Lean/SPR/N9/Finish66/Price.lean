import SPR.N9.Finish66.Physical

/-!
# Coefficients of the quadratic before the positive common factor
-/
namespace SPR.N9.Finish66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66 Low66
open Short66 (charge charge_nn charge_bound scale)
open Short66 (z zY)
open Cap66 (k n₀ n₁ rate cut kp)
open Cross.Cone (N)
variable {G : Gaps} (S : Model G)

def leading (G : Gaps) := 4/5-k G^2*G.ℓ*charge G
def increment (G : Gaps) := G.X*G.Y*(G.ℓ-charge G)*(1+G.X*G.ℓ/(1+z G))
def linear (G : Gaps) := (G.ℓ-charge G)*(k G*charge G)+increment G
def bonus (G : Gaps) :=
  (1-G.H)/(1-G.ℓ*turn G)*(1+G.δ/2)*(1+z G*(1-G.δ)/(1+z G))^2 *
    (turn G-G.X)^2*(9*G.δ/2)
def constantTerm (G : Gaps) := (G.ℓ-charge G)^2/4+bonus G
def factor (G : Gaps) := 720*(1-G.ℓ*turn G)*(1+z G)^2

theorem zp (G : Gaps) : 0 < 1+z G := add_pos one_pos Short66.zp

theorem linear_nonneg (G : Gaps) : 0 ≤ linear G := by
  have := kp G
  have := G.xp
  have := G.yp
  have := G.lp
  have := charge_nn (G := G)
  have := zp G
  have := sub_pos.mpr (Cap66.more (G := G))
  unfold linear increment
  positivity

include S

theorem constant_pos : 0 < constantTerm G := by
  have ht := den S
  have hh := sub_pos.mpr G.h1
  have hd := Low66.dp G
  have := sub_pos.mpr (Cap66.more (G := G))
  unfold constantTerm bonus
  positivity

theorem increment_bound : reduced G S.κ ≤ increment G := by
  have h₁ : 0 < S.κ-G.q := by
    linarith only [S.price₁,G.gp,Cap66.cpos S,G.iw,G.ip]
  have h₂ : S.κ-G.q ≤ G.ℓ-charge G := by
    linarith only [S.kl,charge_bound S.toSource,G.ip]
  have h₃ := Short66.early_bound S.toCoeffs
  rw [zY] at h₃
  have hk : 0 < S.κ := by linarith only [h₁,G.qp]
  have := G.ep
  have := G.xp
  have := G.yp
  unfold reduced increment
  rw [mul_div_right_comm]
  have := h₁.trans_le h₂
  have := G.ep.trans h₃
  gcongr
  exact S.kl.le

end
end SPR.N9.Finish66
