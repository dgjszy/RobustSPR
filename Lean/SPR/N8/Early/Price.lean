import SPR.N8.Early.Residual
import SPR.N7.TwoContactWidthBudget
import SPR.N7.CubicWidthHermite

/-!
# Early price for a common cubic odd width

The purely scalar product inequality from the septic library applies with
its third contact parameter zero. All later roots are handled by the
residual tangent inequality. The logarithmic derivative and gap identities
are adapted from EarlyContactWidth to this new factorization.
-/

namespace SPR.N8.Early

open Polynomial

noncomputable section

/-- Ratio with the physical argument already removed in the residual. -/
def price (g : ℝ → ℝ) (c₁ c₂ c₃ u v t : ℝ) : ℝ :=
  g t * (u-t)^2 * (v-t)^2 / ((c₁-t)*(c₂-t)*(c₃-t))

theorem normalized_deriv_mul {f g : ℝ → ℝ} {a l m : ℝ}
    (hf : HasDerivAt f (f a * l) a) (hg : HasDerivAt g (g a * m) a) :
    HasDerivAt (fun t ↦ f t * g t) ((f a * g a) * (l + m)) a := by
  convert hf.mul hg using 1
  ring

theorem normalized_deriv_div {f g : ℝ → ℝ} {a l m : ℝ}
    (hf : HasDerivAt f (f a * l) a) (hg : HasDerivAt g (g a * m) a) (h : g a ≠ 0) :
    HasDerivAt (fun t ↦ f t / g t) ((f a / g a) * (l - m)) a := by
  convert hf.div hg h using 1
  field_simp

theorem normalized_deriv_gap (a c : ℝ) (h : c - a ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c - t) ((c - a) * (-1 / (c - a))) a := by
  have h' : (c - a) * (-1 / (c - a)) = -1 := by field_simp
  rw [h']
  exact (hasDerivAt_id a).const_sub c

theorem normalized_deriv_gap_sq (a c : ℝ) (h : c - a ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (c - t) ^ 2) ((c - a) ^ 2 * (-2 / (c - a))) a := by
  have hh := normalized_deriv_gap a c h
  convert normalized_deriv_mul hh hh using 1 <;> simp only [pow_two]
  all_goals ring

private theorem price_deriv {g : ℝ → ℝ} {a b c₁ c₂ c₃ u v j : ℝ}
    (hc₁ : a < c₁) (hc₂ : a < c₂) (hc₃ : a < c₃)
    (hu : a < u) (hv : a < v) (hg : Residual a b g j) :
    deriv (price g c₁ c₂ c₃ u v) a = price g c₁ c₂ c₃ u v a *
      ((1 / (c₁-a) + 1 / (c₂-a) + 1 / (c₃-a)) - 2 * (1 / (u-a) + 1 / (v-a)) - j) := by
  have hn := normalized_deriv_mul
    (normalized_deriv_mul hg.diff (normalized_deriv_gap_sq a u (sub_pos.mpr hu).ne'))
    (normalized_deriv_gap_sq a v (sub_pos.mpr hv).ne')
  have hd := normalized_deriv_mul
    (normalized_deriv_mul (normalized_deriv_gap a c₁ (sub_pos.mpr hc₁).ne')
      (normalized_deriv_gap a c₂ (sub_pos.mpr hc₂).ne'))
    (normalized_deriv_gap a c₃ (sub_pos.mpr hc₃).ne')
  have hp : (c₁-a)*(c₂-a)*(c₃-a) ≠ 0 :=
    (mul_pos (mul_pos (sub_pos.mpr hc₁) (sub_pos.mpr hc₂)) (sub_pos.mpr hc₃)).ne'
  convert! (normalized_deriv_div hn hd hp).deriv using 1
  unfold price
  ring

private theorem gap_ratio {a b c : ℝ} (h : a < c) :
    (c - b) / (c - a) = 1 - (b - a) / (c - a) := by
  field_simp [(sub_pos.mpr h).ne']
  ring

private theorem two_gap_product {a b u v : ℝ} (hab : a < b) (hu : b < u) (hv : b < v) :
    let y₁ := (b - a) / (u - a)
    let y₂ := (b - a) / (v - a)
    (1 - y₁) ^ 2 * (1 - y₂) ^ 2 * (1 - (b - a) ^ 2 / ((u - b) * (v - b))) =
      (1 - (y₁ + y₂)) * (1 - y₁) * (1 - y₂) := by
  let y₁ := (b - a) / (u - a)
  let y₂ := (b - a) / (v - a)
  have hgu : (u - b) / (u - a) = 1 - y₁ := gap_ratio (hab.trans hu)
  have hgv : (v - b) / (v - a) = 1 - y₂ := gap_ratio (hab.trans hv)
  have hgu' : 0 < 1 - y₁ := hgu ▸ div_pos (sub_pos.mpr hu) (sub_pos.mpr (hab.trans hu))
  have hgv' : 0 < 1 - y₂ := hgv ▸ div_pos (sub_pos.mpr hv) (sub_pos.mpr (hab.trans hv))
  have hr : (b - a) ^ 2 / ((u - b) * (v - b)) = y₁ * y₂ / ((1 - y₁) * (1 - y₂)) := by
    rw [← hgu, ← hgv]
    dsimp only [y₁, y₂]
    have hn : (b - a) / (u - a) * ((b - a) / (v - a)) =
        (b - a) ^ 2 / ((u - a) * (v - a)) := by rw [pow_two, mul_div_mul_comm]
    have hd : (u - b) / (u - a) * ((v - b) / (v - a)) =
        ((u - b) * (v - b)) / ((u - a) * (v - a)) := by rw [mul_div_mul_comm]
    have hden := mul_ne_zero (sub_pos.mpr (hab.trans hu)).ne' (sub_pos.mpr (hab.trans hv)).ne'
    rw [hn, hd, div_div_div_comm, div_self hden, div_one]
  change (1 - y₁) ^ 2 * (1 - y₂) ^ 2 * (1 - (b - a) ^ 2 / ((u - b) * (v - b))) = _
  rw [hr]
  field_simp [hgu'.ne', hgv'.ne']
  ring

private theorem width_hermite_of_ratio {V : ℝ[X]} {R : ℝ → ℝ} {a b g : ℝ}
    (hab : a < b) (hg : 0 < g) (hpos : 0 < R a) (hRa : R a = V.eval a)
    (hRb : R b = V.eval b) (hRd : deriv R a = V.derivative.eval a)
    (hcomp : 1 + (b - a) * deriv R a / R a < R b / R a * (1 - (b - a) ^ 2 / g)) :
    V.eval b / g < (V.eval b - V.eval a - (b - a) * V.derivative.eval a) / (b - a) ^ 2 := by
  have hmul := mul_lt_mul_of_pos_right hcomp hpos
  have hleft : (1 + (b - a) * deriv R a / R a) * R a = R a + (b - a) * deriv R a := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
  have hright : R b / R a * (1 - (b - a) ^ 2 / g) * R a =
      R b - (R b / g) * (b - a) ^ 2 := by
    field_simp [hpos.ne', hg.ne']
  rw [hleft, hright, hRa, hRb, hRd] at hmul
  apply (lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hab))).mpr
  linarith only [hmul]

private theorem transfer {x y z u v d l r : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hx : x < 1)
    (hyv : y ≤ v) (hzv : z ≤ v) (hvu : v ≤ u)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hr : 1 - d < r)
    (hs : x + y + z = 2 * (u + v) + d + l) :
    1 + l < r * ((1 - (u+v))*(1-u)*(1-v)) / ((1-x)*(1-y)*(1-z)) := by
  have hv := hy.trans hyv
  have hu := hv.trans hvu
  have hs' : u+v < 1 := by linarith
  have hu' : u < 1 := by linarith
  have hv' : v < 1 := by linarith
  have hd' : d < 1 := by linarith
  have hq := mul_pos (mul_pos (sub_pos.mpr hs') (sub_pos.mpr hu')) (sub_pos.mpr hv')
  have hp := mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr (hyv.trans_lt hv')))
    (sub_pos.mpr (hzv.trans_lt hv'))
  have ht := N7.two_contact_budget_product hy hz hx hyv hzv hvu (le_refl (0 : ℝ))
    hd hl (by linarith)
  simp only [sub_zero, one_pow, mul_one] at ht
  apply (lt_div_iff₀ hp).mpr
  refine (mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1+l)).trans_lt ?_
  have h := mul_lt_mul_of_pos_right
    (show (1+l)*(1-l)*(1-d) < r by
      nlinarith only [hr,mul_nonneg (sq_nonneg l) (sub_pos.mpr hd').le]) hq
  linarith only [h]

/-- Two early equalities and the first tangency give a strict upper
bound for the early price in terms of the actual Hermite difference. -/
theorem early_price {g : ℝ → ℝ} {D : ℝ[X]} {a b c₁ c₂ c₃ u v j : ℝ}
    (hab : a < b) (hbc : b < c₁) (hcu : c₁ < u) (huv : u < v)
    (hvc : v < c₂) (hcc : c₂ < c₃) (hg : Residual a b g j)
    (hRa : price g c₁ c₂ c₃ u v a = D.eval a)
    (hRb : price g c₁ c₂ c₃ u v b = D.eval b)
    (hRd : deriv (price g c₁ c₂ c₃ u v) a = D.derivative.eval a)
    (hd : 0 ≤ D.derivative.eval a) :
    D.eval b / ((u - b) * (v - b)) <
      (D.eval b - D.eval a - (b - a) * D.derivative.eval a) / (b - a)^2 := by
  let R := price g c₁ c₂ c₃ u v
  let Δ := b-a
  let l := Δ * deriv R a / R a
  have hΔ : 0 < Δ := sub_pos.mpr hab
  have hbu := hbc.trans hcu
  have hbv := hbu.trans huv
  have hbc₂ := hbv.trans hvc
  have hbc₃ := hbc₂.trans hcc
  have h₁ := sub_pos.mpr (hab.trans hbc)
  have h₂ := sub_pos.mpr (hab.trans hbc₂)
  have h₃ := sub_pos.mpr (hab.trans hbc₃)
  have hua := sub_pos.mpr (hab.trans hbu)
  have hva := sub_pos.mpr (hab.trans hbv)
  have hr : 0 < R a := by
    have := hg.pos
    dsimp [R, price]
    positivity
  have hl : 0 ≤ l := by
    dsimp only [l, R]
    rw [hRd]
    exact div_nonneg (mul_nonneg hΔ.le hd) hr.le
  have hsum : Δ/(c₁-a) + Δ/(c₂-a) + Δ/(c₃-a) =
      2 * (Δ/(u-a) + Δ/(v-a)) + Δ*j + l := by
    have he := price_deriv (hab.trans hbc) (hab.trans hbc₂) (hab.trans hbc₃)
      (hab.trans hbu) (hab.trans hbv) hg
    change deriv R a = R a * _ at he
    dsimp only [l]
    rw [he, mul_left_comm Δ (R a), mul_div_cancel_left₀ _ hr.ne']
    ring
  have ht := transfer (div_nonneg hΔ.le h₂.le) (div_nonneg hΔ.le h₃.le)
    ((div_lt_one h₁).mpr (sub_lt_sub_right hbc _))
    (div_le_div_of_nonneg_left hΔ.le hva (sub_le_sub_right hvc.le _))
    (div_le_div_of_nonneg_left hΔ.le hva (sub_le_sub_right (hvc.trans hcc).le _))
    (div_le_div_of_nonneg_left hΔ.le hua (sub_le_sub_right huv.le _))
    (mul_nonneg hΔ.le hg.slope) hl hg.chord hsum
  apply width_hermite_of_ratio hab (mul_pos (sub_pos.mpr hbu) (sub_pos.mpr hbv))
    hr hRa hRb hRd
  refine lt_of_lt_of_eq ht ?_
  dsimp only [R, price, Δ]
  rw [div_div_div_comm (g b * _ * _)]
  simp only [mul_div_mul_comm, ← div_pow, gap_ratio (hab.trans hbc),
    gap_ratio (hab.trans hbc₂), gap_ratio (hab.trans hbc₃), gap_ratio (hab.trans hbu),
    gap_ratio (hab.trans hbv)]
  rw [← two_gap_product hab hbu hbv]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end SPR.N8.Early
