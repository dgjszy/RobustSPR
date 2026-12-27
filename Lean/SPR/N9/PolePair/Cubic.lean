import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Cubic residuals for a two-point Hermite calculation
-/

namespace SPR.N9.PolePair

noncomputable section


def W (u v t : ℝ) := (t - u) ^ 2 * (t - v) ^ 2
def M (a b t : ℝ) := (t - a) * (t - b)

def poly (A B C D t : ℝ) := ((A * t + B) * t + C) * t + D

def dw (u v p t : ℝ) :=
  (p + t - 2 * u) * (p - v) ^ 2 + (t - u) ^ 2 * (p + t - 2 * v)

def rem (a b u v p z t : ℝ) := z * dw u v p t - (p + t - a - b)

theorem simple (a b u v p z : ℝ) (he : M a b p = z * W u v p) (t : ℝ) :
    M a b t = (p - t) * rem a b u v p z t + z * W u v t := by
  unfold M W at *
  rw [rem,dw]
  linear_combination he

theorem rem_poly (a b u v p z : ℝ) :
    ∃ C D, ∀ t, rem a b u v p z t = poly z (z * (p - 2 * u - 2 * v)) C D t := by
  refine ⟨z * ((p - v) ^ 2 + u ^ 2 - 2 * u * (p - 2 * v)) - 1,rem a b u v p z 0,?_⟩
  intro t
  rw [rem,rem,dw,dw,poly]
  ring

theorem double (u v p A B C D m : ℝ) (he : poly A B C D p = m * W u v p) :
    ∃ E F, ∀ t, poly A B C D t =
      (p - t) * poly m (m * (p - 2 * u - 2 * v) - A) E F t + m * W u v t := by
  refine ⟨m * ((p - v) ^ 2 + u ^ 2 - 2 * u * (p - 2 * v)) - A * p - B,
    m * dw u v p 0 - (A * p ^ 2 + B * p + C),?_⟩
  intro t
  unfold poly W at *
  rw [dw]
  linear_combination he

/-- An identity at p=q too. No simple-pole distinctness is required. -/
theorem positive_gap (a b u v p q : ℝ) :
    (p - u) * (M a b q * dw u v q p - (q + p - a - b) * W u v q) - M a b q * W u v p =
    (p - u) * (q - u) * ((p - a) * (q - u) * ((p - v) * (q - v) + (v - b) * ((p - v) + (q - v))) +
      (u - a) * (q - b) * (p - v) ^ 2) := by
  unfold M W dw
  ring

theorem strict {a b u v p q z : ℝ} (ha : a < u) (hb : b < v) (hu : u < v)
    (hp : v < p) (hq : v < q) (he : M a b q = z * W u v q) :
    z * W u v p < (p - u) * rem a b u v q z p := by
  have h₁ := sub_pos.mpr (hu.trans hp)
  have h₂ := sub_pos.mpr (hu.trans hq)
  have h₃ := sub_pos.mpr (ha.trans (hu.trans hp))
  have h₄ := sub_pos.mpr (hb.trans hq)
  have h₅ := sub_pos.mpr hp
  have h₆ := sub_pos.mpr hq
  have h₇ := sub_pos.mpr ha
  have h₈ := sub_pos.mpr hb
  have h₉ : 0 < W u v q := mul_pos (pow_pos h₂ 2) (pow_pos h₆ 2)
  have h := positive_gap a b u v p q
  rw [he] at h
  have hh : 0 < (p - u) * (z * W u v q * dw u v q p - (q + p - a - b) * W u v q) -
      z * W u v q * W u v p := by rw [h]; positivity
  apply lt_of_mul_lt_mul_right _ h₉.le
  rw [rem]
  linarith only [hh]

end
end SPR.N9.PolePair

