import SPR.N8.Stack.Raise

/-!
# Monotonicity of the secant test in the length of the chord

The needed coefficient inequalities are nonnegative polynomials in
the five rates. Only the repeated two-pair specialization is used.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

namespace Secant

def second (a b c : ℝ) := a^2+4*a*b+b^2+2*(a+b)*c
def third (a b c : ℝ) := 2*a*b*(a+b)+(a^2+4*a*b+b^2)*c
def fourth (a b c : ℝ) := (a*b)^2+2*a*b*(a+b)*c
def fifth (a b c : ℝ) := (a*b)^2*c
def series (e f g m t : ℝ) := e+f*t+g*t^2+m*t^3

theorem expansion (a b c t : ℝ) :
    prod a b c t = 1 + size a b c * t+
      t ^ 2 * series (second a b c) (third a b c) (fourth a b c) (fifth a b c) t := by
  unfold prod size series second third fourth fifth
  ring

variable {a b c p e f g m t u : ℝ}

theorem coefficient (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let p := size a b c
    let e := second a b c
    let f := third a b c
    let g := fourth a b c
    let m := fifth a b c
    0 ≤ e ^ 2 - p * f ∧ 0 ≤ e * f - p * g ∧ 0 ≤ e * g - p * m ∧ 0 ≤ f ^ 2 - p * m := by
  dsimp only [size,second,third,fourth,fifth]
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

theorem strong (ht : 0 < t) (hu : 0 < u) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hm : 0 < m) (ha : 0 ≤ e ^ 2 - p * f) (hb : 0 ≤ e * f - p * g) (hc : 0 ≤ e * g - p * m)
    (hd : 0 ≤ f ^ 2 - p * m) :
    p * (f + g * (t + u) + m * (t ^ 2 + t * u + u ^ 2)) ≤ series e f g m t * series e f g m u := by
  unfold series
  have h : 0 ≤ (e^2-p*f)+(e*f-p*g)*(t+u)+(e*g-p*m)*(t^2+u^2)+(f^2-p*m)*t*u := by
    positivity
  linarith only [h,show 0 ≤ (m*(t^3+u^3))*e+f*t*(g*u^2+m*u^3)+
    f*u*(g*t^2+m*t^3)+(g*t^2+m*t^3)*(g*u^2+m*u^3) by positivity]

theorem propagate (ht : 0 < t) (hu : t ≤ u) (hp : 0 < p) (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (hm : 0 < m) (ha : 0 ≤ e ^ 2 - p * f) (hb : 0 ≤ e * f - p * g)
    (hc : 0 ≤ e * g - p * m) (hd : 0 ≤ f ^ 2 - p * m)
    (h : wins t p (1 + p * t + t ^ 2 * series e f g m t)) :
    series e f g m u < (p - 1) * (p + u * series e f g m u) := by
  have hu' := ht.trans_le hu
  have h₁ : series e f g m t < (p-1)*(p+t*series e f g m t) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
    unfold wins at h
    linarith only [h]
  have h₂ := strong ht hu' he hf hg hm ha hb hc hd
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu)
  have h₄ : (u-t)*(f+g*(t+u)+m*(t^2+t*u+u^2)) = series e f g m u-series e f g m t :=
    by unfold series; ring
  have h₅ := mul_lt_mul_of_pos_right h₁ (show 0 < p+u*series e f g m u by
    unfold series; positivity)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ p+t*series e f g m t by unfold series; positivity)
  linarith only [h₃,congrArg (fun x => p*x) h₄,h₅]

end Secant

end
end SPR.N8.Stack
