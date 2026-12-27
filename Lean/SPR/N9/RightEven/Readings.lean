import SPR.N9.RightEven.Pool

/-!
# Three physical readings without the forward spacing constraint
-/
namespace SPR.N9.RightEven
noncomputable section

open Polynomial SecPair PairJet

namespace Frame
variable (P : Frame)

def plus (ρ π x : ℝ) := (x-ρ)*(x-π)*(x-P.g)*(x-P.δ)

structure Readings (ρ π : ℝ) (L : Rates) : Prop where
  low : (expand P L).eval P.α = plus P ρ π P.α
  mid : (expand P L).eval P.i = plus P ρ π P.i
  high : (expand P L).eval P.Y = plus P ρ π P.Y

def beta (ρ π : ℝ) := P.α + P.i - ρ - π
def theta (ρ π : ℝ) := (ρ-P.α)*(π-P.α)

namespace Readings
variable {P : Frame} {ρ π : ℝ} {L : Rates} (h : Readings P ρ π L)
include h

theorem last :
    L.c = (P.d+P.I)*(P.M+P.I)*theta P ρ π := by
  have he := h.low
  rw [eval_expand,sub_self,mul_zero,add_zero] at he
  rw [he]
  unfold d M plus Frame.I theta
  ring

theorem middle :
    L.b = P.M*(P.d*beta P ρ π-theta P ρ π) - (P.d+P.I)*theta P ρ π := by
  have he := h.mid
  rw [eval_expand,sub_self,mul_zero,add_zero,h.last] at he
  apply mul_left_cancel₀ P.Ip.ne'
  unfold plus Frame.I theta at he
  unfold Frame.d Frame.M at he
  unfold Frame.d Frame.M Frame.I beta theta
  linarith only [he]

theorem first :
    L.a = P.h*P.L-(P.L+P.d)*beta P ρ π+theta P ρ π := by
  have he := h.high
  rw [eval_expand,sub_self,mul_zero,add_zero,h.last,h.middle] at he
  apply mul_left_cancel₀ (mul_pos (sub_pos.mpr P.iY)
    (sub_pos.mpr (P.αi.trans P.iY))).ne'
  unfold plus Frame.I beta theta at he
  unfold Frame.d Frame.M at he
  unfold Frame.h Frame.L Frame.d beta theta
  linarith only [he]
end Readings
end Frame

end
end SPR.N9.RightEven
