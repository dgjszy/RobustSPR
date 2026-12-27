import SPR.N9.Span.Descent
import SPR.N9.Gain.Drop

/-!
# Evaluate the common cost keeping the upper coefficient
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

open Gain

def anchor (t : ℝ) := (t-L.a)*(t-L.b)*(L.x-t) / ((t-L.u)*(t-L.v))
def cost (t : ℝ) := L.anchor t * ((t-L.b)/(t-L.α))

def earlyRatio (t : ℝ) :=
  (t-L.r)/(t-L.a) * ((t-L.s)/(t-L.v)) * ((t-L.β)/(t-L.u))

def pay (t : ℝ) :=
  pair L.h L.l L.y t * pair L.γ L.ζ L.y t / (L.x-t)

theorem cost_eq {t : ℝ} (ht : (L.D.P false).eval t = 0) (ha : L.b < t)
    (hu : t ≠ L.u) (hv : t ≠ L.v) (hx : t < L.x) :
    L.cost t * L.line t = L.A * L.earlyRatio t * L.pay t := by
  have he := L.cross true ht
  rw [L.lower_eval,X₀,F,L.valid.hi_eval,L.valid.edge_eval] at he
  change L.line t * ((t-L.a)*(t-L.b)*(t-L.x)*(t-L.y))^2 =
    (L.D.P true).coeff 4 * ((t-L.r)*(t-L.s)*(t-L.h)*(t-L.l)) *
    (L.F.coeff 4 * ((t-L.α)*(t-L.β)*(t-L.γ)*(t-L.ζ))) at he
  have h₁ := sub_pos.mpr (L.ab.trans ha)
  have h₂ := sub_pos.mpr ha
  have h₃ := sub_pos.mpr (L.αb.trans ha)
  have h₄ := sub_pos.mpr hx
  have h₅ := sub_pos.mpr (hx.trans L.xy)
  have h₆ := sub_ne_zero.mpr hu
  have h₇ := sub_ne_zero.mpr hv
  unfold cost anchor A earlyRatio pay Gain.pair
  field_simp
  rw [← neg_sub L.x t,← neg_sub L.y t,← neg_sub L.h t,← neg_sub L.l t,← neg_sub L.γ t,
    ← neg_sub L.ζ t] at he
  linear_combination he

theorem c_read : L.cost L.c * L.line L.c = L.A * L.earlyRatio L.c * L.pay L.c :=
  L.cost_eq L.cc L.bc L.cu.ne L.cv.ne L.cx

theorem d_read : L.cost L.d * L.line L.d = L.A * L.earlyRatio L.d * L.pay L.d :=
  L.cost_eq L.dd L.bd L.ud.ne' L.vd.ne' L.dx


theorem value_eq {p : ℝ[X]} (h : L.Residual p) {t : ℝ}
    (ht : (L.D.P false).eval t = 0) (hu : t ≠ L.u) (hv : t ≠ L.v) :
    p.eval t = L.line t * L.anchor t ^ 2 * (L.y-t)^2 := by
  have he : L.Q.eval t = L.R.eval t := (L.cross false ht).trans (L.cross true ht).symm
  rw [h.factor,L.lower_eval,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,
    ← neg_sub L.x t,← neg_sub L.y t] at he
  have h₁ := sub_ne_zero.mpr hu
  have h₂ := sub_ne_zero.mpr hv
  unfold line anchor
  field_simp
  linear_combination he

end
end SPR.N9.Span.Layout

