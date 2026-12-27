import SPR.N9.PairWidth.Growth

/-!
# Common data for the ordinary and remote terminal comparisons
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

/-- s=1 for the chart with one missing end, s=0 for the direct regular chart.
The two widths are scaled by the leading coefficients of their own axes. -/
structure Package where
  P : Stage
  ρ : ℝ
  π : ℝ
  K : ℝ
  ξ : ℝ
  s : ℕ
  A : ℝ
  k : ℝ
  E : ℝ[X]
  D : ℝ[X]
  α0 : 0 ≤ P.α
  iK : P.i < K
  ρK : ρ < K
  Kp : K < P.p
  ξπ : ξ < π
  πp : π < P.p
  even : PositiveCoeffs E
  evenDeg : E.natDegree ≤ 4
  odd : PositiveCoeffs D
  oddDeg : D.natDegree ≤ s+3
  oddPos : ∀ t, 0 < t → 0 < D.eval t
  low : E.eval P.α = plus P ρ π P.α
  mid : E.eval P.i = plus P ρ π P.i
  high : E.eval P.Y = plus P ρ π P.Y
  remote : P.Remote A k
  price : ∀ z, P.p ≤ z → D.eval z ≤ P.G.a/P.G.d*(z-P.i)*(z-ξ)*(z-K)*z^s*A

namespace Package
variable (T : Package)

theorem hp : 0 < T.P.p := (T.α0.trans_lt T.P.αi).trans T.P.ip

def B := (T.P.shift T.P.i * (T.P.shift T.K)⁻¹) *
  (T.P.shift T.ρ * (T.P.shift T.K)⁻¹) *
  (T.P.X * (T.P.shift T.K)⁻¹) * (T.P.X * (T.P.shift T.P.α)⁻¹) *
  (jet T.P.toSpan T.D * (T.P.X⁻¹)^(T.s+3))

def J := (T.P.shift T.P.i * (T.P.shift T.K)⁻¹)^2 *
  (T.P.shift T.ξ * (T.P.shift T.π)⁻¹) * T.P.X⁻¹

theorem Xi : T.P.X*T.P.X⁻¹ = 1 := by
  simpa only [Span.shift,const_zero,sub_zero] using T.P.inverse T.hp

theorem B_down : Down T.B := by
  have hk : Down (T.P.X * (T.P.shift T.K)⁻¹) := by
    have hf := T.P.ratio (T.α0.trans (T.P.αi.trans T.iK).le) T.Kp
    rwa [show T.P.shift 0 = T.P.X by simp [Span.shift]] at hf
  have ha : Down (T.P.X * (T.P.shift T.P.α)⁻¹) := by
    have hf := T.P.ratio T.α0 T.P.αp
    rwa [show T.P.shift 0 = T.P.X by simp [Span.shift]] at hf
  exact ((((T.P.ratio T.iK.le T.Kp).mul (T.P.ratio T.ρK.le T.Kp)).mul hk).mul ha).mul
    (scaledDown T.hp T.odd T.oddDeg T.oddPos)

theorem J_down : Down (T.P.X*T.J) := by
  rw [J,mul_left_comm,T.Xi,mul_one]
  exact (power (T.P.ratio T.iK.le T.Kp) 2).mul (T.P.ratio T.ξπ.le T.πp)

end Package

end
end SPR.N9.PairWidth
