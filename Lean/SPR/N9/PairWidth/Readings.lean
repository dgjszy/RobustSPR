import SPR.N9.PairWidth.Newton

/-!
# The three physical evaluations of the common width
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

variable (P : Stage)

def plus (ρ π x : ℝ) := (x-ρ)*(x-π)*(x-P.γ)*(x-P.δ)

structure Readings (ρ π : ℝ) (L : Rates) : Prop where
  low : (expand P L).eval P.α = plus P ρ π P.α
  mid : (expand P L).eval P.i = plus P ρ π P.i
  high : (expand P L).eval P.Y = plus P ρ π P.Y

def beta (ρ π : ℝ) := P.α + P.i - ρ - π
def theta (ρ π : ℝ) := (ρ-P.α)*(π-P.α)

namespace Readings
variable {P : Stage} {ρ π : ℝ} {L : Rates} (h : Readings P ρ π L)
include h

theorem last :
    L.c = (P.G.d+P.I)*(P.G.M+P.I)*theta P ρ π := by
  have he := h.low
  rw [eval_expand,sub_self,mul_zero,add_zero] at he
  rw [he,P.de,P.Me]
  unfold plus Stage.I theta
  ring

theorem middle :
    L.b = P.G.M*(P.G.d*beta P ρ π-theta P ρ π) - (P.G.d+P.I)*theta P ρ π := by
  have he := h.mid
  rw [eval_expand,sub_self,mul_zero,add_zero,h.last,P.de,P.Me] at he
  apply mul_left_cancel₀ P.Ip.ne'
  rw [P.de,P.Me]
  unfold plus Stage.I theta at he
  unfold Stage.I beta theta
  linarith only [he]

theorem first :
    L.a = P.G.c*P.G.L-(P.G.L+P.G.d)*beta P ρ π+theta P ρ π := by
  have he := h.high
  rw [eval_expand,sub_self,mul_zero,add_zero,h.last,h.middle,P.de,P.Me] at he
  apply mul_left_cancel₀ (mul_pos (sub_pos.mpr P.iY)
    (sub_pos.mpr (P.αi.trans P.iY))).ne'
  rw [P.c,P.Le,P.de]
  unfold plus Stage.I beta theta at he
  unfold beta theta
  linarith only [he]
end Readings

end
end SPR.N9.PairWidth
