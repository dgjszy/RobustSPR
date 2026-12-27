import SPR.N9.PeakPlace.Distance

/-!
# Factoring the right translation about the very same peak
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

namespace Place
variable (P : Place)

def right (x : ℝ) := P.t*(1+x)
def unit (x : ℝ) := (1+P.u P.c*x)*(1+P.u P.d*x)*(1+x)^4

theorem unit_pos {x : ℝ} (hp : 0 < x) : 0 < P.unit x := by
  have hc : 0 < P.u P.c := P.model.Cp
  have hd : 0 < P.u P.d := P.model.Ip
  unfold unit
  positivity

theorem advance (x : ℝ) {a : ℝ} (ha : a < P.t) :
    P.right x-a = (P.t-a)*(1+P.u a*x) := by
  have := sub_pos.mpr ha
  rw [right,u]; field_simp; ring

theorem advance_last (x : ℝ) :
    P.z-P.right x = (P.z-P.t)*(1-P.v P.z*x) := by
  have := sub_pos.mpr P.tz
  rw [right,v]; field_simp; ring

theorem advance_linear (x : ℝ) :
    P.right x+P.Λ = (P.t+P.Λ)*(1+P.ν*x) := by
  have := add_pos P.tp P.Λp
  rw [right,ν]; field_simp; ring

theorem advance_quad (x : ℝ) :
    P.L.val (P.right x) = P.L.val P.t*(1+2*P.α*x+P.β*x^2) := by
  have := P.lp
  rw [right,α,β]; field_simp
  unfold SPR.N8.Twin.Pair.val SPR.N8.Twin.quad
  ring

theorem S_right {x : ℝ} (hx : 0 < x) :
    P.S (P.right x) = P.model.val x * (P.S P.t*P.unit x) := by
  have h : P.model.val x*P.unit x =
      (1+P.u P.y*x)^2*(1+P.ν*x)*(1+P.u P.x*x)^2*(1+P.u P.τ*x)^2*
        (1+2*P.α*x+P.β*x^2) := div_mul_cancel₀ _ (P.unit_pos hx).ne'
  rw [mul_left_comm,h,Box.S,P.advance x P.xt,P.advance x P.yt,P.advance x P.τt,
    P.advance_linear,P.advance_quad,Box.S]
  simp only [mul_pow,mul_comm,mul_left_comm,mul_assoc]

end Place
end
end SPR.N9.PeakPlace
