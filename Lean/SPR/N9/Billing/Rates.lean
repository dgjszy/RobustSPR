import SPR.N9.Billing.Sheets

/-!
# Direct logarithmic derivatives of the two normalized width costs
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


open SPR.N8.Middle (slope)
open SPR.N8.Fourth (Rate)

def eRate (y : ℝ) := slope S.E y + 2 / (S.L.u - y) + 2 / (S.L.v - y) + 1 / (S.L.k - y) +
    1 / (S.L.j - y) - 1 / (S.L.l - y) + 1 / (S.L.z - y) + 1 / (S.L.N - y) + 1 / (S.L.W₄ - y)

def base := 2 + 2 * S.V + S.K + S.H - S.D + S.n + S.N + S.R₁

theorem wRate {y : ℝ} (hu : y < S.L.u) :
    Rate y (PolePair.W S.L.u S.L.v) (-(2 / (S.L.u - y) + 2 / (S.L.v - y))) := by
  have h₀ := (Quartet.down hu).square.mul (Quartet.down (hu.trans S.L.uv)).square
  have he : PolePair.W S.L.u S.L.v = fun z ↦ (S.L.u - z) ^ 2 * (S.L.v - z) ^ 2 := by
    ext z
    rw [PolePair.W]
    ring
  rw [he]
  convert h₀ using 1
  ring

theorem eRate_ok {y : ℝ} (hp : 0 < y) (hu : y < S.L.u) :
    Rate y S.even (S.eRate y) := by
  have hv := hu.trans S.L.uv
  have hk := hv.trans S.L.vk
  have hh := hv.trans S.L.vh
  have hj := hh.trans S.L.hj
  have hl := hj.trans S.L.jl
  have hz := hl.trans S.L.lz
  have hN := hh.trans S.L.hN
  have hw := hN.trans (S.L.Nn.trans S.L.nW₄)
  have h₀ := (Quartet.down hl).mul (Quartet.polynomial S.E (S.L.ok.pos false _ hp))
  have h₁ := (Rate.constant S.L.θ).mul (S.wRate hu)
  have h₂ := (h₁.mul (Quartet.down hk)).mul (Quartet.down hj)
  have h₃ := ((h₂.mul (Quartet.down hz)).mul (Quartet.down hN)).mul (Quartet.down hw)
  have h₄ := mul_pos (mul_pos S.L.θp (S.wave hu)) (sub_pos.mpr hk)
  have h₅ := mul_pos (mul_pos h₄ (sub_pos.mpr hj)) (sub_pos.mpr hz)
  have h₆ := mul_pos (mul_pos h₅ (sub_pos.mpr hN)) (sub_pos.mpr hw)
  convert! Quartet.divide h₀ h₃ h₆ using 1
  rw [eRate]
  unfold SPR.N8.Middle.slope
  ring

theorem oRate : Rate S.a S.odd (S.base - S.p + slope S.O S.a) := by
  have hd := Quartet.down S.L.ad
  have hh := (Quartet.down S.L.ak).mul (Quartet.down S.L.ah)
  have hψ := Quartet.divide hd hh (mul_pos (sub_pos.mpr S.L.ak) (sub_pos.mpr S.L.ah))
  have h₁ := ((Quartet.unit S.L.ap).mul hψ).mul (Quartet.polynomial S.O (S.L.ok.pos true _ S.L.ap))
  have h₂ := ((Rate.constant S.L.θ).mul (Quartet.rise S.L.ra)).mul (S.wRate S.L.au)
  have h₃ := (h₂.mul (Quartet.down S.L.aN)).mul (Quartet.down S.L.aW₄)
  have h₄ := mul_pos (mul_pos S.L.θp S.L.mp) (S.wave S.L.au)
  have h₅ := mul_pos (mul_pos h₄ (sub_pos.mpr S.L.aN)) (sub_pos.mpr S.L.aW₄)
  convert! Quartet.divide h₁ h₃ h₅ using 1
  rw [base,p,n,V,K,H,D,N,R₁]
  unfold SPR.N8.Middle.slope
  rw [show S.L.u - S.L.a = 1 from S.ueq]
  ring

theorem excess : S.eRate S.a - S.base ≤ S.V + S.e - S.n := by
  have he : S.eRate S.a = S.e + 2 + 2 * S.V + S.K + S.J - S.L₁ + S.Z + S.N + S.R₁ := by
    rw [eRate,S.ueq,e,V,K,J,L₁,Z,N,R₁]
    ring
  rw [he,base]
  linarith only [S.DV,S.JH,S.ZL]

end Site

end
end SPR.N9.Billing

