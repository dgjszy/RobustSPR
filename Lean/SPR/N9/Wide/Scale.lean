import SPR.N9.Wide.Gain
import SPR.N8.Bridge112.Width
import SPR.N8.Bridge112.Slope

/-!
# Physical distances and first price with no symmetry assumption on a,b
-/
namespace SPR.N9.Wide
noncomputable section

open SPR.N8
/-- Physical distances shared by octic and nonic endpoints. -/
structure Distances where
  P : Bridge112.Positions
  price : 1 < P.price
  zy : P.z < P.h

namespace Distances

variable (U : Distances)

def R := U.P.s - U.P.r

theorem rp : 0 < U.R := sub_pos.mpr (U.P.ra.trans (U.P.ab.trans U.P.bs))

def G : Geometry := by
  let P := U.P
  let u := U.R
  have hr := U.rp
  have ht := P.head.trans (P.ra.trans (P.ab.trans P.bs))
  have hh := P.sd.trans P.dh
  have hs := P.sd.trans P.dx
  have hk := hs.trans P.xb
  have hn := (hk.trans (P.bk.trans P.kg)).trans P.gn
  have hj := hh.trans P.hj
  have hy := hs.trans P.xz
  have hal : 0 < P.s := P.wp.trans P.ws
  have hp := P.rp
  refine ⟨P.s / u,(P.a - P.r) / u,(P.s - P.b) / u,(P.s - P.c) / u,(P.s - P.w) / u,
    (P.s - P.η) / u,u / (P.d - P.s),u / (P.x - P.s),u / (P.z - P.s),u / (P.h - P.s),
    u / (P.j - P.s),u / (P.l - P.s),u / (P.β - P.s),u / (P.N - P.s),u / (P.s - P.τ),
    (one_lt_div hr).mpr (sub_lt_self _ hp),div_pos (sub_pos.mpr P.ra) hr,
    (div_lt_div_iff_of_pos_right hr).mpr (sub_lt_sub_left P.eb _),?_,
    div_pos (sub_pos.mpr P.ws) hr,(div_lt_div_iff_of_pos_right hr).mpr
      (sub_lt_sub_left P.cw _),(div_lt_div_iff_of_pos_right hr).mpr (sub_lt_sub_left P.bc _),
    div_pos hr (sub_pos.mpr (hj.trans P.jl)),
    div_lt_div_of_pos_left hr (sub_pos.mpr hj) (sub_lt_sub_right P.jl _),
    div_lt_div_of_pos_left hr (sub_pos.mpr hh) (sub_lt_sub_right P.hj _),
    div_lt_div_of_pos_left hr (sub_pos.mpr hy) (sub_lt_sub_right U.zy _),
    div_lt_div_of_pos_left hr (sub_pos.mpr hk) (sub_lt_sub_right (P.bk.trans P.kz) _),
    div_lt_div_of_pos_left hr (sub_pos.mpr hs) (sub_lt_sub_right P.xb _),
    div_lt_div_of_pos_left hr (sub_pos.mpr P.sd) (sub_lt_sub_right P.dx _),
    div_le_div_of_nonneg_left hr.le (sub_pos.mpr hn) (sub_le_sub_right P.nl _),?_,
    (div_lt_one (sub_pos.mpr ht)).mpr (sub_lt_sub_left P.head _)⟩
  · rw [lt_sub_iff_add_lt,← add_div,div_lt_one hr]
    change _ < P.s - P.r
    linarith only [P.ar.trans P.re]
  · rw [one_div,inv_div]
    exact div_lt_div_of_pos_left hr (sub_pos.mpr ht) (sub_lt_self _ P.tp)

theorem s : U.R * U.G.s = U.P.s := mul_div_cancel₀ _ U.rp.ne'
theorem z : U.R * U.G.z = U.P.a - U.P.r := mul_div_cancel₀ _ U.rp.ne'
theorem a : U.R * U.G.a = U.P.s - U.P.a := by
  rw [Geometry.a,mul_sub,mul_one,U.z,R]
  ring

theorem b : U.R * U.G.b = U.P.s - U.P.b := mul_div_cancel₀ _ U.rp.ne'
theorem c : U.R * U.G.c = U.P.s - U.P.c := mul_div_cancel₀ _ U.rp.ne'
theorem w : U.R * U.G.w = U.P.s - U.P.w := mul_div_cancel₀ _ U.rp.ne'
theorem i : U.R * U.G.i = U.P.s - U.P.η := mul_div_cancel₀ _ U.rp.ne'

theorem δ : U.G.Δ * (U.P.s - U.P.τ) = U.R :=
  div_mul_cancel₀ _ (sub_pos.mpr (U.P.head.trans (U.P.ra.trans (U.P.ab.trans U.P.bs)))).ne'

theorem d : U.G.d * (U.P.d - U.P.s) = U.R :=
  div_mul_cancel₀ _ (sub_pos.mpr U.P.sd).ne'

theorem x : U.G.x * (U.P.x - U.P.s) = U.R :=
  div_mul_cancel₀ _ (sub_pos.mpr (U.P.sd.trans U.P.dx)).ne'

theorem y : U.G.y * (U.P.z - U.P.s) = U.R :=
  div_mul_cancel₀ _ (sub_pos.mpr (U.P.sd.trans (U.P.dx.trans U.P.xz))).ne'

theorem h : U.G.h * (U.P.h - U.P.s) = U.R :=
  div_mul_cancel₀ _ (sub_pos.mpr (U.P.sd.trans U.P.dh)).ne'

theorem j : U.G.j * (U.P.j - U.P.s) = U.R :=
  div_mul_cancel₀ _ (sub_pos.mpr (U.P.sd.trans (U.P.dh.trans U.P.hj))).ne'

theorem l : U.G.l * (U.P.l - U.P.s) = U.R :=
  div_mul_cancel₀ _ (sub_pos.mpr (U.P.sd.trans (U.P.dh.trans (U.P.hj.trans U.P.jl)))).ne'

theorem K : U.G.K * (U.P.β - U.P.s) = U.R :=
  div_mul_cancel₀ _ (sub_pos.mpr (U.P.sd.trans (U.P.dx.trans U.P.xb))).ne'

theorem N : U.G.N * (U.P.N - U.P.s) = U.R :=
  div_mul_cancel₀ _ (sub_pos.mpr (U.P.sd.trans (U.P.dx.trans (U.P.xb.trans
    (U.P.bk.trans (U.P.kg.trans U.P.gn)))))).ne'

end Distances

namespace Distances

variable (U : Distances)

/-- Convert any late factor at an early point. -/
theorem far {x v e y : ℝ} (hx : U.R * x = U.P.s - v) (he : e * (y - U.P.s) = U.R) :
    e * (y - v) = U.R * (1 + x * e) := by
  linear_combination he - e*hx

theorem first {x v : ℝ} (hx : U.R * x = U.P.s - v) :
    U.G.Δ * (v - U.P.τ) = U.R * (1 - x * U.G.Δ) := by
  linear_combination U.δ + U.G.Δ*hx

theorem shift {x v : ℝ} (hx : U.R * x = U.P.s - v) :
    U.R * (U.G.s - x) = v := by
  rw [mul_sub,U.s,hx]
  ring

theorem unit_ratio {a b x y t : ℝ} (ht : t ≠ 0) (h : t * a = U.R * x)
    (k : t * b = U.R * y) : a / b = x / y := by
  rw [← mul_div_mul_left a b ht,h,k,mul_div_mul_left _ _ U.rp.ne']

theorem standardized :
    U.P.price = (1 - U.G.b * U.G.Δ) / (1 - U.G.a * U.G.Δ)*
      ((1 + U.G.b * U.G.d) / (1 + U.G.a * U.G.d)) *
        ((1 + U.G.b * U.G.y) / (1 + U.G.a * U.G.y)) := by
  unfold Bridge112.Positions.price
  rw [U.unit_ratio U.G.Δp.ne' (U.first U.b) (U.first U.a),
    U.unit_ratio U.G.dp.ne' (U.far U.b U.d) (U.far U.a U.d),
    U.unit_ratio U.G.yp.ne' (U.far U.b U.y) (U.far U.a U.y)]

theorem price_bound : U.G.L < U.G.m0 := by
  have hh := U.price
  rw [U.standardized] at hh
  let G := U.G
  change 1 < (1-G.b*G.Δ)/(1-G.a*G.Δ)*
      ((1+G.b*G.d)/(1+G.a*G.d))*((1+G.b*G.y)/(1+G.a*G.y)) at hh
  change G.L < G.m0
  have he := sub_pos.mpr ((mul_lt_of_lt_one_right G.ap G.D1).trans G.a1)
  have u_0 := G.bp
  have u_1 := G.ap
  have u_2 := G.dp
  have u_3 := G.yp
  unfold Geometry.L Geometry.m0
  have he' : 0 < 1-G.Δ*G.a := by rwa [mul_comm]
  field_simp at hh ⊢
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr G.ba).le
  linarith only [hh]

theorem margin {x v : ℝ} (hx : U.R * x = U.P.s - v) :
    U.P.margin v = U.G.rate x := by
  have he : U.R*(1-x) = v-U.P.r := by
    rw [mul_sub,mul_one,hx,R]
    ring
  unfold Bridge112.Positions.margin Geometry.rate
  rw [← he,← U.z,mul_div_mul_left _ _ U.rp.ne',
    ← U.shift U.a,← U.shift hx,mul_div_mul_left _ _ U.rp.ne']
  rw [U.shift U.a,U.shift hx,U.unit_ratio U.G.hp.ne' (U.far hx U.h) (U.far U.a U.h),
    U.unit_ratio U.G.dp.ne' (U.far U.a U.d) (U.far hx U.d)]

theorem gain {x v : ℝ} (hx : U.R * x = U.P.s - v) :
    U.P.gain v = x / U.G.a * U.G.rate x := by
  rw [Bridge112.Positions.gain,U.margin hx,← hx,← U.a,mul_div_mul_left _ _ U.rp.ne']

end Distances

namespace Distances

variable (U : Distances)

theorem difference {x v y t : ℝ} (hx : U.R * x = U.P.s - v) (hy : U.R * y = U.P.s - t) :
    U.R * (x - y) = t - v := by rw [mul_sub,hx,hy]; ring

theorem inverse {x v : ℝ} (hx : x * (v - U.P.s) = U.R) (hp : 0 < x) :
    U.R * U.P.right v = x / (1 + U.G.w * x) := by
  have he := U.far U.w hx
  have hw := U.G.wp
  have hh : 0 < v - U.P.w := pos_of_mul_pos_right
    (he.trans_gt (mul_pos U.rp (by positivity))) hp.le
  unfold Bridge112.Positions.right
  field_simp
  linarith only [he]

def allowance := 1 - (U.P.w - U.P.η) * (U.P.right U.P.β + U.P.right U.P.N)

theorem alpha : U.allowance =
    1 - (U.G.i - U.G.w) * (U.G.K / (1 + U.G.w * U.G.K) + U.G.N / (1 + U.G.w * U.G.N)) := by
  rw [allowance,← U.difference U.i U.w,mul_comm U.R,
    mul_assoc,mul_add,U.inverse U.K U.G.Kp,U.inverse U.N U.G.Np]

theorem early
    (hc : U.P.gain U.P.b * ((U.P.w - U.P.b) / (U.P.w - U.P.a)) < (U.P.c - U.P.b) / (U.P.c - U.P.a))
    (ht : (U.P.w - U.P.η) * (U.P.c - U.P.a) * U.P.gain U.P.w / ((U.P.w - U.P.c) * (U.P.w - U.P.a)) <
      U.allowance) : Early U.G := by
  refine ⟨U.price_bound,?_,?_⟩
  · have hh := hc
    rw [U.gain U.b,← U.difference U.b U.w,← U.difference U.a U.w,
      ← U.difference U.b U.c,← U.difference U.a U.c,
      mul_div_mul_left _ _ U.rp.ne',mul_div_mul_left _ _ U.rp.ne'] at hh
    exact hh
  · have hh := ht
    rw [U.gain U.w,← U.difference U.i U.w,← U.difference U.a U.c,
      ← U.difference U.c U.w,← U.difference U.a U.w,U.alpha] at hh
    have hr := U.rp
    have hw := sub_pos.mpr U.G.wa
    have hc := sub_pos.mpr U.G.wc
    convert hh using 1
    field_simp

end Distances

end
end SPR.N9.Wide
