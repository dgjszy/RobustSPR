import SPR.N9.Pole.Far

/-!
# Two far readings decide the only coefficient of unknown sign
-/

namespace SPR.N9.Pole

open Polynomial

noncomputable section


variable {p : ℝ[X]} {a b u v w y j z t e n r k B : ℝ}

def At (p : ℝ[X]) (a b u v w y k B t : ℝ) : Prop :=
  ((t-u)*(t-v))^2 * p.eval t = (k*t+B) * ((t-a)*(t-b)*(t-w)*(t-y))^2

theorem At.eq (h : At p a b u v w y k B t) (he : Expansion p a y e n r)
    (ha : a < b) (hb : b < w) (hw : w < y) (hy : y < t) :
    k*t+B = (p.coeff 5*t + outer a y e (value p y a) (slope p y a) n r t) *
      (1+fee b u v w t)^2 := by
  rw [← fee_eq hb (hw.trans hy),outer,← he.outside (ha.trans (hb.trans hw)) hy]
  have hp := sub_pos.mpr (ha.trans (hb.trans (hw.trans hy)))
  have hq := sub_pos.mpr (hb.trans (hw.trans hy))
  have hs := sub_pos.mpr (hw.trans hy)
  have hr := sub_pos.mpr hy
  field_simp
  unfold At at h
  convert h.symm using 1 <;> ring

private theorem prices {x X r R q : ℝ}
    (hj : 0 < j) (hz : j < z) (he : 0 < e) (he' : e < R) (hr : R < r)
    (hx : 0 < X) (hf : z * X < j * x) (hq : 0 ≤ q)
    (h : k * j + B = (q * j + r) * (1 + x) ^ 2)
    (h' : k * z + B = (q * z + R) * (1 + X) ^ 2) :
    k < q ∧ e < B := by
  have hR := he.trans he'
  have hX : X < x := (mul_lt_mul_iff_right₀ hj).mp
    ((mul_lt_mul_of_pos_right hz hx).trans hf)
  have hp : (1+X)^2 < (1+x)^2 := by gcongr
  have hm : z*X*(2+X) < j*x*(2+x) := by
    have := hj.trans hz
    have := hx.trans hX
    exact mul_lt_mul hf (add_le_add_right hX.le _) (by positivity) (by positivity)
  have hk : k < q := by
    apply (mul_lt_mul_iff_left₀ (sub_pos.mpr hz)).mp
    linarith only [h,h',mul_le_mul_of_nonneg_left hm.le hq,
      mul_lt_mul_of_pos_left hp hR,mul_lt_mul_of_pos_right hr (sq_pos_of_pos
        (show 0 < 1+x by linarith only [hx,hX]))]
  refine ⟨hk,?_⟩
  have hm' : q*z+R < (q*z+R)*(1+X)^2 :=
    lt_mul_of_one_lt_right (add_pos_of_nonneg_of_pos (mul_nonneg hq (hj.trans hz).le) hR)
      (one_lt_pow₀ (lt_add_of_pos_right 1 hx) (by decide))
  linarith only [h',hm',he',mul_lt_mul_of_pos_right hk (hj.trans hz)]

theorem Expansion.positive (he : Expansion p a y e n r)
    (ha : 0 < a) (hb : a < b) (hu : b < u) (hv : u < v) (hw : v < w) (hy : w < y)
    (hj : y < j) (hz : j < z) (hs : u + v < b + w)
    (hA : 0 < value p y a) (hd : 0 < slope p y a) (hq : 0 ≤ p.coeff 5)
    (h₀ : 0 < p.eval 0) (hn : 0 ≤ p.eval y)
    (hc : At p a b u v w y k B j) (hc' : At p a b u v w y k B z)
    (hgate : k < p.coeff 5 → B ≤ e) : 0 < r := by
  by_contra! hr
  have hp := ha.trans hb
  have h₁ := hu.trans (hv.trans hw)
  have h₂ := hb.trans (h₁.trans hy)
  have ho := outer_lt (e := e) ha h₂ hj hz hA hd (he.nn hn ha h₂) hr
  have hh := prices ((hp.trans h₁).trans (hy.trans hj)) hz (he.ep h₀) ho.1 ho.2
    (fee_pos hs hu hv hw (hy.trans (hj.trans hz))) (fee_drop hp hs hu hv hw (hy.trans hj) hz)
    hq (hc.eq he hb h₁ hy hj) (hc'.eq he hb h₁ hy (hj.trans hz))
  exact hh.2.not_ge (hgate hh.1)

end
end SPR.N9.Pole

