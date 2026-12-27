import SPR.N9.LowJet.Gain
import SPR.N9.Plane.Other

/-!
# Three margins with a common lower value of z
-/
namespace SPR.N9.Plane.Data
noncomputable section

open LowJet
variable (P : Data)

def ξ := 5 * P.Y / 6
def Z₀ := P.U₀ - P.L - P.U₀ * P.ξ
def E₀ := P.Z₀ - (P.U₀ - P.b) * P.ξ
def D₀ := P.Z₀ - 3 / 2 * P.ξ

theorem ξp : 0 < P.ξ := div_pos (mul_pos (by norm_num) P.Yp) (by norm_num)
theorem ξ_lt : P.ξ < P.ρ ^ 2 := by
  rw [ξ,P.gain_eq]
  have hh := P.hp
  field_simp
  linarith only [mul_lt_mul_of_pos_right P.th (pow_pos P.rhop 2),
    mul_pos P.hp (pow_pos P.rhop 2)]

theorem theta_z : P.p * P.θ < P.lowZ := by
  rw [θ,← mul_div_assoc,lowZ,div_lt_div_iff₀ (add_pos P.Tp P.pp)
    (add_pos P.pp (mul_pos P.ηp P.Tp))]
  linarith only [mul_pos (mul_pos (mul_pos P.pp (add_pos P.pp P.Lp)) P.Tp)
    (sub_pos.mpr P.η1)]

namespace Tests
variable {P} (g : P.Tests)
include g

theorem ξ1 : P.ξ < 1 := P.ξ_lt.trans (g.rho_k.trans P.k1)

/-- The bound is valid without differentiating the expression at fixed gain. -/
theorem offset (h : P.h ≤ 1 / 2) : 0 < P.Z₀ + P.b := by
  have hr := sub_pos.mpr (g.rho_k.trans P.k1)
  have hu := (sub_pos.mpr P.h1).trans g.U_gt
  have he : P.U₀ * (1 - P.ρ ^ 2) =
      (1 - P.h) * (1 - P.ρ ^ 2) + (1 - P.b) * (1 - P.t) * P.ρ ^ 2 := by
    rw [U₀,add_mul,div_mul_cancel₀ _ hr.ne']
  have h₁ := mul_pos (mul_pos (sub_pos.mpr P.b1) (sub_pos.mpr P.th)) (pow_pos P.rhop 2)
  have h₂ := mul_pos (mul_pos P.bp (sub_pos.mpr P.th)) (pow_pos P.rhop 2)
  have hb := (mul_lt_of_lt_one_right P.bp (g.rho_k.trans P.k1)).trans P.bh
  rw [Z₀,L,P.ell_eq h]
  linarith only [he,h₁,h₂,hb,mul_lt_mul_of_pos_left P.ξ_lt hu]

theorem ξbound (h : P.h ≤ 1 / 2) (hp : P.p ≤ 3 / 2) :
    P.T - P.L < P.ξ * (P.T + P.p) := by
  apply (div_lt_iff₀ (add_pos P.Tp P.pp)).mp
  change P.θ < P.ξ
  unfold ξ
  linarith only [g.gain h hp]

theorem Eneg (h : P.h ≤ 1 / 2) (hp : P.p ≤ 3 / 2) : P.E₀ < 0 := by
  rw [E₀,Z₀]
  rcases le_total (2 * P.ξ) 1 with hs|hs
  · linarith only [g.ξbound h hp,mul_nonneg (sub_nonneg.mpr
      (show P.U₀ ≤ P.T from le_max_left _ _)) (sub_nonneg.mpr hs),
      mul_lt_mul_of_pos_right P.T_lower P.ξp]
  have hb : P.b ≤ P.L := le_add_of_nonneg_right P.ell0
  have hu := hb.trans_lt (g.U_L h)
  linarith only [hb,mul_nonneg (sub_nonneg.mpr hs) (sub_pos.mpr hu).le,
    mul_pos P.bp P.ξp]

theorem Z_bound (h : P.h ≤ 1 / 2) (hp : P.p ≤ 3 / 2) : P.Z₀ < P.p * P.θ := by
  have hh : P.θ < P.ξ := (div_lt_iff₀ (add_pos P.Tp P.pp)).mpr (g.ξbound h hp)
  have ht : P.θ * (P.T + P.p) = P.T - P.L :=
    div_mul_cancel₀ _ (add_pos P.Tp P.pp).ne'
  rw [Z₀]
  linarith only [ht,mul_lt_mul_of_pos_left hh (P.Lp.trans (g.U_L h)),
    mul_nonneg (sub_nonneg.mpr (show P.U₀ ≤ P.T from le_max_left _ _))
      (sub_pos.mpr (hh.trans g.ξ1)).le]
end Tests
end
end SPR.N9.Plane.Data
