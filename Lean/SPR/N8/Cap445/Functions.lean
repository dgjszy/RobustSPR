import Mathlib.Tactic

/-!
# The two ratios in symmetric coordinates
-/

namespace SPR.N8.Cap445

noncomputable section

def G (s d : ℝ) := 1 + 4 * s - d
def pair (s t v : ℝ) := t + 2 * s * v + v ^ 2
def base (s t z : ℝ) := 1 + 2 * s * z + t * z ^ 2

def shifted (z s t l : ℝ) :=
  (1-z) * (1+G s 0*z) * pair s t l / ((1-l*z) * (G s 0+l) * base s t z)

def original (z s t d l : ℝ) :=
  (1-z) * (1+d*z) * l * (1+G s d*z) * pair s t l /
    ((l+(1+l)*d/2) * (1-l) * (G s d+l) * base s t z)

/-- The same expression before dividing numerator and denominator.
The last argument is fixed to zero for the first kind of chart. -/
def score (shift : Bool) (c e z s t d l : ℝ) :=
  if shift then c*(1-l*z)*(G s d+l)*base s t z - e*(1-z)*(1+G s d*z)*pair s t l
  else c*(2*l+(1+l)*d)*(1-l)*(G s d+l)*base s t z -
    2*e*(1-z)*(1+d*z)*l*(1+G s d*z)*pair s t l

theorem shifted_le {c e z s t l : ℝ}
    (h : 0 ≤ score true c e z s t 0 l)
    (he : 0 < e) (hz : 0 ≤ z) (hz' : z < 1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hl : 0 ≤ l) (hl' : l ≤ 1) :
    shifted z s t l ≤ c / e := by
  have hp := sub_pos.mpr ((mul_le_of_le_one_left hz hl').trans_lt hz')
  have hg : 0 < G s 0 := by unfold G; linarith only [hs]
  have hb : 0 < base s t z := by unfold base; positivity
  rw [shifted, div_le_div_iff₀ (by positivity) he]
  simp only [score, if_true] at h
  linarith only [h]

theorem original_le {c e z s t d l : ℝ}
    (h : 0 ≤ score false c e z s t d l)
    (he : 0 < e) (hz : 0 ≤ z) (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hd' : d ≤ s) (hl : 0 < l) (hl' : l < 1) :
    original z s t d l ≤ c / e := by
  have hg : 0 < G s d := by unfold G; linarith only [hs, hd']
  have hb : 0 < base s t z := by unfold base; positivity
  have hq := sub_pos.mpr hl'
  rw [original, div_le_div_iff₀ (by positivity) he]
  simp only [score, Bool.false_eq_true, if_false] at h
  linarith only [h]

end
end SPR.N8.Cap445
