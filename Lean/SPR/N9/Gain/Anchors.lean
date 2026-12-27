import SPR.N9.Horizontal.Lift
import SPR.N9.Gain.Drop

/-!
# The two common readings before and after cancellation
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Gain

noncomputable section

variable (L : Layout 5)


def line (t : ℝ) := L.lower * t + L.intercept
def anchor (t : ℝ) := (t-L.a)*(t-L.b)*(L.x-t) / ((t-L.u)*(t-L.v))
def cost (t : ℝ) := L.anchor t * ((t-L.b)/(t-L.α))

def earlyRatio (t : ℝ) :=
  (t-L.r)/(t-L.a) * ((t-L.s)/(t-L.v)) * ((t-L.β)/(t-L.u))

def pay (t : ℝ) :=
  pair L.h L.l L.y t * pair L.γ L.ζ L.y t / (L.x-t)

theorem cp : 0 < L.c := L.rp.trans L.rc
theorem dp : 0 < L.d := L.cp.trans L.cd
theorem dx : L.d < L.x := L.dh.trans L.hx
theorem ad : L.a < L.d := L.ac.trans L.cd
theorem bd : L.b < L.d := L.bc.trans L.cd
theorem αd : L.α < L.d := L.αc.trans L.cd
theorem ud : L.u < L.d := L.uv.trans L.vd
theorem yl : L.y < L.l := L.yj.trans L.jl
theorem yζ : L.y < L.ζ := L.yj.trans L.jζ
theorem hy : L.h < L.y := L.hx.trans L.xy₅
theorem βd : L.β < L.d := L.βv.trans L.vd

theorem line_pos {t : ℝ} (ht : 0 < t) : 0 < L.line t :=
  add_pos (mul_pos L.lower_pos ht) L.intercept_pos

theorem cost_eq {t : ℝ} (ht : (L.D.P true).eval t = 0) (ha : L.b < t)
    (hu : t ≠ L.u) (hv : t ≠ L.v) (hx : t < L.x) :
    L.cost t * L.line t = L.A * L.earlyRatio t * L.pay t := by
  have he := L.cross false ht
  rw [L.lower_eval,X₀,F,L.valid.weak_eval,L.valid.edge_eval] at he
  change L.line t * ((t-L.a)*(t-L.b)*(t-L.x)*(t-L.y))^2 =
    (L.D.P false).coeff 4 * ((t-L.r)*(t-L.s)*(t-L.h)*(t-L.l)) *
    (L.F.coeff 4 * ((t-L.α)*(t-L.β)*(t-L.γ)*(t-L.ζ))) at he
  have h₁ := sub_pos.mpr (L.ab.trans ha)
  have h₂ := sub_pos.mpr ha
  have h₃ := sub_pos.mpr (L.αb.trans ha)
  have h₄ := sub_pos.mpr hx
  have h₅ := sub_pos.mpr (hx.trans L.xy₅)
  have h₆ := sub_ne_zero.mpr hu
  have h₇ := sub_ne_zero.mpr hv
  unfold cost anchor A earlyRatio pay Gain.pair
  field_simp
  rw [← neg_sub L.x t,← neg_sub L.y t,← neg_sub L.h t,← neg_sub L.l t,← neg_sub L.γ t,
    ← neg_sub L.ζ t] at he
  linear_combination he

theorem c_read : L.cost L.c * L.line L.c = L.A * L.earlyRatio L.c * L.pay L.c :=
  L.cost_eq L.cc L.bc L.cu.ne L.cv.ne L.cx₅

theorem d_read : L.cost L.d * L.line L.d = L.A * L.earlyRatio L.d * L.pay L.d :=
  L.cost_eq L.dd L.bd L.ud.ne' L.vd.ne' L.dx

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem value_eq {t : ℝ} (ht : (L.D.P true).eval t = 0)
    (hu : t ≠ L.u) (hv : t ≠ L.v) (hx : t < L.x) :
    Tilt.N p L.y t = L.line t * L.anchor t ^ 2 := by
  have he : L.Q.eval t = L.R.eval t := (L.cross true ht).trans (L.cross false ht).symm
  rw [h.factor,L.lower_eval,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,
    ← neg_sub L.x t,← neg_sub L.y t] at he
  have h₁ := sub_ne_zero.mpr hu
  have h₂ := sub_ne_zero.mpr hv
  have h₃ := sub_pos.mpr (hx.trans L.xy₅)
  unfold Tilt.N line anchor
  field_simp
  linear_combination he

end Residual


end
end SPR.N9.Crown.Layout


