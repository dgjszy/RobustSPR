import SPR.N8.Bounds445.MassBounds

/-!
# Lower price at a from the signed projection
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem fee₁ (P : Profile) :
    P.G.a+(1-P.G.a)*P.κ = Profile.feeA P.G := by
  unfold Profile.feeA Profile.κ
  have hp := P.G.xp
  field_simp
  ring

theorem fee₂ (P : Profile) :
    P.G.a+(1-P.G.a)*P.G.J = Profile.feeB P.G := by
  unfold Profile.feeB Geometry.J
  have hp := P.G.yp
  field_simp
  ring

theorem value₀ (P : Profile) (x : ℝ) :
    (x+(1-x)*P.U)^2 ≤ P.Q.f (-x)*P.V := by
  rw [P.square]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr P.variance))

theorem value₁ (P : Profile) :
    max (P.G.a-P.G.z*Real.sqrt P.V) 0 ^ 2 ≤ P.Q.f (-P.G.a)*P.V := by
  apply le_trans _ (value₀ P _)
  have he := Real.le_sqrt_of_sq_le
    (show (-P.U)^2 ≤ P.V from by rw [neg_sq]; exact P.variance)
  have hh : P.G.a-P.G.z*Real.sqrt P.V ≤ P.G.a+(1-P.G.a)*P.U := by
    rw [show 1-P.G.a = P.G.z by linarith only [P.G.az]]
    linarith only [mul_le_mul_of_nonneg_left he P.G.zp.le]
  rcases le_total (P.G.a-P.G.z*Real.sqrt P.V) 0 with hp|hp
  · rw [max_eq_right hp,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [max_eq_left hp]
    exact pow_le_pow_left₀ hp hh _

include h

theorem kLo : Lo (quot b.t b.K) P.κ :=
  lower h.t h.K P.κp.le (P.kappa.symm.trans (mul_comm _ _)).le

theorem gainX : Lo b.gainX (Profile.feeA P.G) :=
  (mixLo h.a h.kLo P.G.a1.le (κ₁ P)).to (fee₁ P).le

theorem gainY : Lo b.gainY (Profile.feeB P.G) :=
  (mixLo h.a h.j P.G.a1.le P.G.J1.le).to (fee₂ P).le

theorem signPos (hp : b.pos = true) : P.up = P.U :=
  max_eq_left (by simpa only [hp,if_true] using h.sign)

theorem valueA : Lo b.valueA (P.g P.G.a) := by
  unfold Cell.valueA
  dsimp only
  split
  · rename_i hp
    have hh := mixLo h.a h.u P.G.a1.le P.u1
    rw [h.signPos hp] at hh
    exact (hh.square.to (value₀ P _)).div h.N P.np
  · have hh := cutLo h.a (h.Z.mul h.V.sqrt) (le_max_right _ 0) (le_max_left _ _)
    exact (hh.square.to (value₁ P)).div h.N P.np

end Fits

end
end SPR.N8.Bounds445
