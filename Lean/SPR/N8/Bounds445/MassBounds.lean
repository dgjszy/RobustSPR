import SPR.N8.Bounds445.Start

/-!
# Keeping the quadratic mass positive under truncation of the projection
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem s (P : Profile) : 1 + P.r = P.G.s := by unfold Profile.r; ring

theorem σ₀ (P : Profile) : 1 + P.V - 2 * P.up ≤ P.σ := by
  linarith only [P.identity, show P.U ≤ P.up from le_max_left _ _]

theorem σ₁ (P : Profile) : (1 - P.up) ^ 2 ≤ P.σ := by
  linarith only [σ₀ P, P.up_var]

theorem κ₁ (P : Profile) : P.κ ≤ 1 := (P.κJ.trans P.G.J1).le

theorem weight₀ (P : Profile) :
    P.κ ^ 2 * ((1 + P.r) * P.G.J * P.V) ≤
      P.lam₀ * P.G.i * (P.G.U * P.M * P.n) * P.G.t := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos P.G.kp)
  rw [s]
  have hh := mul_le_mul_of_nonneg_right P.upperV P.G.tpos.le
  linear_combination hh +
    (P.G.s * P.G.J * P.V * (P.G.k * P.κ + P.G.t)) * P.kappa

theorem hiRoot {a : ℕ} {x : ℝ} (hx : 0 ≤ x) (hh : Hi a (x ^ 2)) : Hi (topRoot a) x :=
  hh.sqrt.to hx (Real.sqrt_sq hx).ge

theorem loRoot {a : ℕ} {x : ℝ} (hx : 0 ≤ x) (hh : Lo a (x ^ 2)) : Lo (root a) x :=
  hh.sqrt.to (Real.sqrt_sq hx).le

include h

theorem uLo : Lo b.uLo P.up :=
  h.u.best ((h.x.mul h.n).to ((mul_comm _ _).trans P.ux.symm).le)

theorem uHi : Hi b.uHi P.up :=
  h.U.best (((h.X.mul h.N).to P.unn ((mul_comm _ _).trans P.ux.symm).ge).best
    ((halfHi (h.J.add h.N)).to P.unn (by linarith only [P.up_sum])))

theorem sigma : Lo b.sigma P.σ :=
  ((h.uHi.comp P.u1).square.to (σ₁ P)).best
    (cutLo (Lo.one.add h.v) (h.uHi.times 2) P.σp.le (by simpa using σ₀ P))

theorem massFloor (V : Conditions P) : Lo b.massFloor P.V := by
  have hh : (P.G.a * P.G.b) / (1 + P.r) ≤ P.G.a * P.G.b * P.G.Δ := by
    rw [s, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left P.G.Dp.le (mul_pos P.G.ap P.G.bp).le
  have ht := (h.a.mul h.b).div (Hi.one.add h.R) (add_pos zero_lt_one P.rpos)
  exact (((ht.to hh).square).mul h.sigma).to V.lower

theorem vLo (V : Conditions P) : Lo b.vLo P.V :=
  h.v.best ((h.massFloor V).best (h.uLo.square.to P.up_var))

theorem ratioCost : Hi b.ratioCost (P.lam₀ * P.G.i * (P.G.U * P.M * P.n)) :=
  (h.L.mul h.I).mul ((h.wide.mul h.M).mul h.N)

theorem kappa (V : Conditions P) : Hi b.kappa P.κ := by
  have hd := ((Lo.one.add h.r).mul h.j).mul (h.vLo V)
  have hm := (h.ratioCost.mul h.T).cross hd (sq_nonneg _)
    (pow_le_one₀ P.κp.le (κ₁ _)) (weight₀ _)
  exact (h.J.to P.κp.le P.κJ.le).best ((hiRoot P.κp.le hm).best
    (h.T.cross h.k P.κp.le (κ₁ _) ((mul_comm _ _).trans P.kappa).le))

end Fits

end
end SPR.N8.Bounds445
