import SPR.N8.Stack.Match

/-!
# Raising all five denominator rates simultaneously
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

namespace Secant

def size (a b c : ℝ) := 2*(a+b)+c
def prod (a b c t : ℝ) := (1+c*t)*(1+b*t)^2*(1+a*t)^2

variable {a b c e t : ℝ}

theorem five (ht : 0 < t) (he : 0 < e) (hb : e ≤ b) (ha : e ≤ a) (hc : 0 ≤ c) :
    safe t e (size a b c) (prod a b c t) 4 ∧ 1 + size a b c * t ≤ prod a b c t := by
  have hb' := he.le.trans hb
  have ha' := he.le.trans ha
  have r₀ := base t e c (1+c*t)
  have u₀ : 1+c*t ≤ 1+c*t := le_rfl
  have r₁ := push ht hc u₀ he hb r₀
  have u₁ := more ht hc u₀ hb'
  have r₂ := push ht (add_nonneg hc hb') u₁ he hb r₁
  have u₂ := more ht (add_nonneg hc hb') u₁ hb'
  have r₃ := push ht (by positivity) u₂ he ha r₂
  have u₃ := more ht (by positivity) u₂ ha'
  have r₄ := push ht (by positivity) u₃ he ha r₃
  have u₄ := more ht (by positivity) u₃ ha'
  rw [show size a b c = c+b+b+a+a by unfold size; ring,
    show prod a b c t = (1+c*t)*(1+b*t)*(1+b*t)*(1+a*t)*(1+a*t) by unfold prod; ring]
  exact ⟨r₄,u₄⟩

def Growth (t p q d f : ℝ) :=
  p ≤ q ∧ 0 ≤ d ∧ d ≤ f ∧ f - d ≤ (q - p) * t * f

theorem grow {p q d f r s : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hs : r ≤ s)
    (h : Growth t p q d f) : Growth t (p + r) (q + s) (d * (1 + r * t)) (f * (1 + s * t)) := by
  obtain ⟨hp,hd,hf,he⟩ := h
  have hu := hd.trans hf
  have hv := hr.trans hs
  have hg : 0 ≤ 1+r*t := by positivity
  have hh := mul_le_mul hf (add_le_add_right (mul_le_mul_of_nonneg_right hs ht.le) 1)
    hg hu
  refine ⟨add_le_add hp hs,mul_nonneg hd hg,hh,?_⟩
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ 1+s*t by positivity),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) ht.le)
      (show 0 ≤ f*(1+s*t)-d by linarith only [hf,mul_nonneg hu (mul_nonneg hv ht.le)])]

theorem lift {u v w : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : a ≤ u) (hv : b ≤ v) (hw : c ≤ w) (hp : 1 < size a b c)
    (he : wins t (size a b c) (prod a b c t)) : wins t (size u v w) (prod u v w t) := by
  have hx := grow ht hc hw (show Growth t 0 0 1 1 by simp [Growth])
  have hy := grow ht ha hu (grow ht ha hu (grow ht hb hv (grow ht hb hv hx)))
  have hz : Growth t (size a b c) (size u v w) (prod a b c t) (prod u v w t) := by
    unfold size prod
    convert hy using 1 <;> ring
  unfold wins at *
  linarith only [he,hz.2.2.2,mul_nonneg (mul_nonneg (sub_pos.mpr hp).le ht.le)
    (sub_nonneg.mpr hz.2.2.1)]

end Secant

end
end SPR.N8.Stack
