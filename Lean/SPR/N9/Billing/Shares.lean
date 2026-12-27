import SPR.N9.Billing.Site
import SPR.N9.Quartet.Rate
import SPR.N8.Middle.Width

/-!
# Reading the two ordinary widths in the same normalization
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


open SPR.N8.Middle (Width slope)

def density (y : ℝ) := S.L.bottom y * PolePair.W S.L.u S.L.v y * (y - S.L.r)

def even (y : ℝ) :=
  (S.L.l - y) * S.E.eval y / (S.L.θ * PolePair.W S.L.u S.L.v y *
    (S.L.k - y) * (S.L.j - y) * (S.L.z - y) * (S.L.N - y) * (S.L.W₄ - y))

def odd (y : ℝ) := y * ψ S.L.d S.L.k S.L.h y * S.O.eval y /
  (S.L.θ * (y - S.L.r) * PolePair.W S.L.u S.L.v y * (S.L.N - y) * (S.L.W₄ - y))

def m := S.L.start / (S.a - S.L.r) / S.g₀
def M := S.C * S.odd S.a / S.g₀
def Y := S.even S.a / S.even S.b
def e := slope S.E S.a
def eb := slope S.E S.b

theorem eWidth : Width S.E :=
  ⟨(natDegree_sub_le ..).trans (max_le (S.L.ok.edge false true) (S.L.ok.edge false false)),
    S.L.ok.widths false,S.L.ok.pos false⟩
theorem oWidth : Width S.O :=
  ⟨(natDegree_sub_le ..).trans (max_le (S.L.ok.edge true true) (S.L.ok.edge true false)),
    S.L.ok.widths true,S.L.ok.pos true⟩

theorem en : 0 ≤ S.e := S.eWidth.slope_nonneg S.L.ap
theorem ebn : 0 ≤ S.eb := S.eWidth.slope_nonneg S.bpos
theorem mp : 0 < S.m := div_pos (div_pos Frame.Resolution.start_pos S.L.mp) S.gp
theorem m1 : S.m < 1 := by
  rw [m,div_lt_one S.gp]
  exact lt_add_of_pos_right _ (S.R.help_pos S.L.ak)

variable {y : ℝ}

theorem wave (hy : y < S.L.u) : 0 < PolePair.W S.L.u S.L.v y :=
  wp hy.ne (hy.trans S.L.uv).ne

theorem dens (hr : S.L.r < y) (hy : y < S.L.u) : 0 < S.density y :=
  mul_pos (mul_pos (S.L.bottom_pos (hy.trans (S.L.uv.trans S.L.vk))) (S.wave hy))
    (sub_pos.mpr hr)

theorem ep (hp : 0 < y) (hy : y < S.L.u) : 0 < S.even y := by
  have hk := hy.trans (S.L.uv.trans S.L.vk)
  have hh := hk.trans S.L.kh
  have h₁ := mul_pos S.L.θp (S.wave hy)
  have h₂ := mul_pos h₁ (sub_pos.mpr hk)
  have h₃ := mul_pos h₂ (sub_pos.mpr (hh.trans S.L.hj))
  have h₄ := mul_pos h₃ (sub_pos.mpr (hh.trans (S.L.hj.trans S.L.jz)))
  have h₅ := mul_pos h₄ (sub_pos.mpr (hh.trans S.L.hN))
  exact div_pos (mul_pos (sub_pos.mpr (hh.trans (S.L.hj.trans S.L.jl)))
    (S.L.ok.pos false _ hp)) (mul_pos h₅
      (sub_pos.mpr (hh.trans (S.L.hN.trans (S.L.Nn.trans S.L.nW₄)))))

theorem op (hr : S.L.r < y) (hy : y < S.L.u) : 0 < S.odd y := by
  have hp := S.L.rp.trans hr
  have h₁ := mul_pos (mul_pos S.L.θp (sub_pos.mpr hr)) (S.wave hy)
  have h₂ := hy.trans (S.L.uv.trans (S.L.vh.trans S.L.hN))
  have h₃ := positive_ψ (hy.trans (S.L.uv.trans S.L.vd)) S.L.dk S.L.kh
  exact div_pos (mul_pos (mul_pos hp h₃) (S.L.ok.pos true _ hp))
    (mul_pos (mul_pos h₁ (sub_pos.mpr h₂)) (sub_pos.mpr (h₂.trans (S.L.Nn.trans S.L.nW₄))))

theorem eap : 0 < S.even S.a := S.ep S.L.ap S.L.au
theorem ebp : 0 < S.even S.b := S.ep S.bpos (S.L.bu S.mark)
theorem oap : 0 < S.odd S.a := S.op S.L.ra S.L.au
theorem Mp : 0 < S.M := div_pos (mul_pos S.Cp S.oap) S.gp
theorem Yp : 0 < S.Y := div_pos S.eap S.ebp

end Site

end
end SPR.N9.Billing

