import SPR.N9.Shoulder.Constant

/-!
# Propagation of an upper bound for the growth of three linear factors
-/

namespace SPR.N9.Shoulder

noncomputable section

variable {a b c h s d x G N : ℝ}

def power (a b c s : ℝ) := (1 + a * s) * (1 + b * s) * (1 + c * s)

def slope (a b c s : ℝ) := a + b + c + (a * b + (a + b) * c) * s + a * b * c * s ^ 2

theorem ray : power a b c s = 1 + s * slope a b c s := by
  unfold power slope
  ring

theorem gap_mono (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 ≤ h) (hs : h < s) :
    slope a b c s - slope a b c h <
      (s - h) * slope a b c h * slope a b c s := by
  have h₁ : a * b + (a + b) * c + a * b * c * (s + h) < slope a b c h * slope a b c s := by
    have hp := hh.trans_lt hs
    rw [← sub_pos,slope,slope]
    ring_nf
    positivity
  linarith only [mul_lt_mul_of_pos_left h₁ (sub_pos.mpr hs),
    show slope a b c s - slope a b c h =
      (s - h) * (a * b + (a + b) * c + a * b * c * (s + h)) by unfold slope; ring]

theorem gap_bound (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 ≤ h) (hs : h < s)
    (he : N - x < power a b c s * (N - x - s)) :
    1 < (N - x - h) * slope a b c h := by
  have hp := hh.trans_lt hs
  have h₁ : 0 < slope a b c h := by unfold slope; positivity
  have h₂ : 0 < slope a b c s := by unfold slope; positivity
  rw [ray] at he
  have hl : 1 < slope a b c s * (N - x - s) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [he]
  apply lt_of_mul_lt_mul_left _ h₂.le
  linarith only [gap_mono ha hb hc hh hs,mul_lt_mul_of_pos_left hl h₁]
end
end SPR.N9.Shoulder

