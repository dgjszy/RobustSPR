import SPR.N8.Scale44.Geometry
import SPR.N8.Bridge112.Width

/-!
# One scale for the two physical windows
-/

namespace SPR.N8.Scale44

open Polynomial

noncomputable section

/-- Physical distances shared by octic and nonic endpoints. -/
structure Distances where
  P : Bridge112.Positions
  sep : P.a + P.b < P.r + P.s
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
    (div_lt_div_iff_of_pos_right hr).mpr ?_,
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
  · have hh : P.a + P.b < P.r + P.s := U.sep
    linarith only [hh]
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

/-- Complete physical data before choosing distance units. -/
structure Units where
  P : Bridge112.Data
  sep : P.a + P.b < P.r + P.s
  price : 1 < P.price
  zy : P.z < P.h

namespace Units

variable (U : Units)

def coordinates : Distances := ⟨U.P.toPositions,U.sep,U.price,U.zy⟩

def R := U.P.s - U.P.r
def G := U.coordinates.G

theorem rp : 0 < U.R := U.coordinates.rp
theorem s : U.R * U.G.s = U.P.s := U.coordinates.s
theorem z : U.R * U.G.z = U.P.a - U.P.r := U.coordinates.z
theorem a : U.R * U.G.a = U.P.s - U.P.a := U.coordinates.a
theorem b : U.R * U.G.b = U.P.s - U.P.b := U.coordinates.b
theorem c : U.R * U.G.c = U.P.s - U.P.c := U.coordinates.c
theorem w : U.R * U.G.w = U.P.s - U.P.w := U.coordinates.w
theorem i : U.R * U.G.i = U.P.s - U.P.η := U.coordinates.i
theorem δ : U.G.Δ * (U.P.s - U.P.τ) = U.R := U.coordinates.δ
theorem d : U.G.d * (U.P.d - U.P.s) = U.R := U.coordinates.d
theorem x : U.G.x * (U.P.x - U.P.s) = U.R := U.coordinates.x
theorem y : U.G.y * (U.P.z - U.P.s) = U.R := U.coordinates.y
theorem h : U.G.h * (U.P.h - U.P.s) = U.R := U.coordinates.h
theorem j : U.G.j * (U.P.j - U.P.s) = U.R := U.coordinates.j
theorem l : U.G.l * (U.P.l - U.P.s) = U.R := U.coordinates.l
theorem K : U.G.K * (U.P.β - U.P.s) = U.R := U.coordinates.K
theorem N : U.G.N * (U.P.N - U.P.s) = U.R := U.coordinates.N

end Units

end
end SPR.N8.Scale44
