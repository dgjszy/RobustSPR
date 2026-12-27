import SPR.N9.Crest.Tilt

/-!
# A factored first divided difference on the whole middle band
-/
namespace SPR.N9.Crest
noncomputable section

/-- A decreasing pair straddles b, and h is to the right of both arguments. -/
structure Descent where
  a : ℝ
  t : ℝ
  b : ℝ
  u : ℝ
  h : ℝ
  k : ℝ
  μ : ℝ
  s : ℝ
  c : ℝ
  ap : 0 < a
  at' : a < t
  tb : t < b
  bu : b < u
  uh : u < h
  h1 : h < 1
  kp : 0 < k
  k1 : k < 1
  mp : 0 < μ
  m1 : μ < 1
  sz : 0 ≤ s
  sc : s < c
  dec : fee a k μ u * ((c + u) * (s + t)) < fee a k μ t * ((c + t) * (s + u))

namespace Descent
variable (P : Descent)
theorem cp : 0 < P.c := P.sz.trans_lt P.sc
theorem tp : 0 < P.t := P.ap.trans P.at'
theorem bp : 0 < P.b := P.tp.trans P.tb
theorem up : 0 < P.u := P.bp.trans P.bu
theorem hp : 0 < P.h := P.up.trans P.uh
theorem tu : P.t < P.u := P.tb.trans P.bu
theorem bh : P.b < P.h := P.bu.trans P.uh

def extra (x y : ℝ) := (1 - P.k) * P.μ *
  ((P.c + x) / (1 - P.k * P.μ * x)) * ((P.s + y) / (1 - P.μ * y))

def test (x y : ℝ) :=
  (x - P.a) / (P.s + x) * (y / (P.c + y)) * (P.c - P.s + P.extra x y)

theorem factor {x y : ℝ} (hx : P.a < x) (hy : x < y) (hh : y < 1) :
    fee P.a P.k P.μ y * ((P.c + y) * (P.s + x)) <
      fee P.a P.k P.μ x * ((P.c + x) * (P.s + y)) ↔ P.a < P.test x y := by
  have hp := P.ap.trans hx
  have hq := hp.trans hy
  have hm := (mul_lt_of_lt_one_left P.mp P.k1).trans P.m1
  have hx' := unit_mul hp (hy.trans hh) hm.le
  have hy' := unit_mul hq hh hm.le
  have hv := unit_mul hq hh P.m1.le
  have hs := add_pos_of_nonneg_of_pos P.sz hp
  have hc := add_pos P.cp hq
  rw [fee,fee,one_sub_div hq.ne',one_sub_div hp.ne',div_mul_div_comm,div_mul_div_comm,
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_div_iff₀ (mul_pos hy' hq) (mul_pos hx' hp)]
  unfold test extra
  rw [div_mul_div_comm,div_mul_eq_mul_div,lt_div_iff₀ (mul_pos hs hc),
    ← mul_div_assoc _ (P.c + x),div_mul_div_comm,add_div' _ _ _ (mul_ne_zero hx'.ne' hv.ne'),
    ← mul_div_assoc,lt_div_iff₀ (mul_pos hx' hv)]
  conv_rhs => rw [← mul_lt_mul_iff_right₀ (sub_pos.mpr hy)]
  constructor <;> intro h <;> linarith only [h]
end Descent

end
end SPR.N9.Crest
