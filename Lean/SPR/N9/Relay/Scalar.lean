import Mathlib.Tactic

/-!
# A one-coordinate comparison for two affine residuals
-/

namespace SPR.N9.Relay

noncomputable section


def V (a b c d : ℝ) := (1-a)*(1-b)*(1-c)*(1-d)
def W (a b c d : ℝ) := a*b*c*d
def S (a b c d : ℝ) := a+b+c+d

structure Rise (H x y a b c d : ℝ) : Prop where
  direct : x ^ 2+2*H*a < y ^ 2+2*H*b
  normalized : (x ^ 2-H)/c ^ 2 < (y ^ 2-H)/d ^ 2
  strict : y ^ 2 < H

variable {x y z p q r a b c H : ℝ}

theorem Rise.trans (f : Rise H x y a b p q) (g : Rise H y z b c q r) :
    Rise H x z a c p r :=
  ⟨f.direct.trans g.direct,f.normalized.trans g.normalized,g.strict⟩

theorem step (hx : 0 < x) (hy : x < y) (h : y < 1)
    (hz : 0 < z) (hp : 0 < p) (hh : (1 - x) * z ^ 2 ≤ H) (t : ℝ) :
    Rise H ((1-x)*z) ((1-y)*z) (x+t) (y+t) (x*p) (y*p) := by
  have hd := sub_pos.mpr hy
  have he := sq_pos_of_pos hz
  have hu := sub_nonneg.mpr hh
  constructor
  · have hh' := mul_pos hd (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu)
      (mul_pos hd he))
    linarith only [hh']
  · rw [div_lt_div_iff₀ (sq_pos_of_pos (mul_pos hx hp))
      (sq_pos_of_pos (mul_pos (hx.trans hy) hp))]
    have hh' := mul_pos (sq_pos_of_pos hp) (mul_pos hd
      (add_pos_of_nonneg_of_pos (mul_nonneg (add_pos hx (hx.trans hy)).le hu)
        (mul_pos (mul_pos hx hd) he)))
    linarith only [hh']
  · have hh' := mul_pos (mul_pos (sub_pos.mpr h) (hx.trans hy)) he
    linarith only [hh',mul_pos hd he,hh]

theorem Rise.price (f : Rise H x y a b p q) (hp : 0 < p) (hq : 0 < q)
    {m n w : ℝ} (hw : 0 < w) (hn : 0 < n) (h : m * q ^ 2 ≤ n * p ^ 2) :
    (w+n)*x ^ 2-(w+m)*y ^ 2 < (n-m+2*w*(b-a))*H := by
  have h₁ := (div_lt_div_iff₀ (sq_pos_of_pos hp) (sq_pos_of_pos hq)).mp f.normalized
  have h₂ := mul_lt_mul_of_pos_left h₁ hn
  have h₃ := mul_le_mul_of_nonpos_right h (sub_nonpos.mpr f.strict.le)
  have h₄ := mul_lt_mul_of_pos_right f.direct (mul_pos hw (sq_pos_of_pos hq))
  apply lt_of_mul_lt_mul_right _ (sq_nonneg q)
  linarith only [h₂,h₃,h₄]

end
end SPR.N9.Relay

