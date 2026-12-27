import SPR.N9.Tilt.Quadratic

/-!
# Products of rising secants from one left endpoint
-/

namespace SPR.N9.Tilt

open Polynomial SPR.N8.Twin

noncomputable section



variable {a b c d u y : ℝ} {f g : ℝ → ℝ}

def slope (f : ℝ → ℝ) (a t : ℝ) := (f t - f a) / (t-a)

structure Rising (f : ℝ → ℝ) (a y : ℝ) : Prop where
  initial : 0 ≤ f a
  above : ∀ x, a < x → x < y → 0 ≤ slope f a x
  mono : ∀ x t, a < x → x < t → t < y → slope f a x ≤ slope f a t

namespace Rising

theorem read (f : ℝ → ℝ) (hb : a < b) :
    f b = f a + (b-a) * slope f a b := by
  rw [slope,mul_comm (b-a),div_mul_cancel₀ _ (sub_pos.mpr hb).ne']
  ring

theorem mul (hf : Rising f a y) (hg : Rising g a y) :
    Rising (fun t ↦ f t * g t) a y := by
  have he (x : ℝ) (hx : a < x) :
      slope (fun t ↦ f t * g t) a x = slope f a x * g a + slope g a x * f a +
        (x-a) * slope f a x * slope g a x := by
    have h₁ := sub_pos.mpr hx
    unfold slope
    field_simp
    ring
  have ha := hf.initial
  have hb := hg.initial
  refine ⟨mul_nonneg ha hb,?_,?_⟩
  · intro x hx hy
    rw [he x hx]
    have := hf.above x hx hy
    have := hg.above x hx hy
    have := sub_pos.mpr hx
    positivity
  intro x t hx ht hy
  rw [he x hx,he t (hx.trans ht)]
  have := hf.above x hx (ht.trans hy)
  have := hg.above x hx (ht.trans hy)
  have := hf.above t (hx.trans ht) hy
  have := hg.above t (hx.trans ht) hy
  have := sub_pos.mpr hx
  have := sub_pos.mpr (hx.trans ht)
  have h₁ := hf.mono x t hx ht hy
  have h₂ := hg.mono x t hx ht hy
  gcongr

theorem chord (hf : Rising f a y) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hdy : d < y) {v : ℝ} (hv : 0 < v)
    (hh : f a * (v + (b - a)) < f b * v) :
    (c - a + v + (d - c)) * f c < (c - a + v) * f d := by
  have h₁ := hf.mono b c hab hbc (hcd.trans hdy)
  have h₂ := hf.mono c d (hab.trans hbc) hcd hdy
  rw [read f hab] at hh
  have hs : f a < v * slope f a c := by
    apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hab)).mp
    linarith only [hh,mul_le_mul_of_nonneg_left h₁ (mul_pos (sub_pos.mpr hab) hv).le]
  have hp := sub_pos.mpr (hab.trans hbc)
  have hq := sub_pos.mpr (hab.trans (hbc.trans hcd))
  rw [read f (hab.trans hbc),read f (hab.trans (hbc.trans hcd))]
  linarith only [mul_lt_mul_of_pos_left hs (sub_pos.mpr hcd),
    mul_le_mul_of_nonneg_left h₂ (mul_pos (add_pos hp hv) hq).le]

theorem line {q θ : ℝ} (hq : 0 < q) (ht : 0 < θ) (ha : 0 < a) (y : ℝ) :
    Rising (fun t ↦ q * (t+θ)) a y := by
  have he (x : ℝ) (hx : a < x) : slope (fun t ↦ q * (t+θ)) a x = q := by
    have hm := sub_pos.mpr hx
    rw [slope,div_eq_iff hm.ne']
    ring
  exact ⟨mul_nonneg hq.le (add_pos ha ht).le,fun x hx _ ↦ (he x hx).trans_ge hq.le,
    fun x t hx ht _ ↦ by rw [he x hx,he t (hx.trans ht)]⟩

theorem first (A : Pair) (ha : 0 < a) (hm : A.m < a) (y : ℝ) : Rising A.val a y := by
  have he (x : ℝ) (hx : a < x) : slope A.val a x = x+a-2*A.m := by
    rw [slope,div_eq_iff (sub_pos.mpr hx).ne']
    unfold Pair.val quad
    ring
  refine ⟨A.nn ha.le,?_,?_⟩
  · intro x hx _
    rw [he x hx]
    linarith only [hx,hm]
  intro x t hx ht _
  rw [he x hx,he t (hx.trans ht)]
  linarith only [ht]

end Rising

end
end SPR.N9.Tilt

