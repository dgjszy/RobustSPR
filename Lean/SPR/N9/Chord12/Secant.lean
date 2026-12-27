import SPR.N9.Twelve.Frame

/-!
# Three-point convexity with positive decreasing factors
-/
namespace SPR.N9.Chord12
noncomputable section

open SPR.N8
variable {a b c : ℝ} {f g : ℝ → ℝ}

def bend (a b c : ℝ) (f : ℝ → ℝ) := (c-b)*f a + (b-a)*f c - (c-a)*f b

/-- Only the three marked positions are used. -/
structure Falling (a b c : ℝ) (f : ℝ → ℝ) : Prop where
  last : 0 < f c
  left : f b ≤ f a
  right : f c ≤ f b
  convex : 0 ≤ bend a b c f

theorem Falling.mul (u : Falling a b c f) (v : Falling a b c g)
    (hab : a < b) (hbc : b < c) : Falling a b c (fun t => f t*g t) := by
  have hp := u.last.trans_le u.right
  have hq := v.last.trans_le v.right
  refine ⟨mul_pos u.last v.last,mul_le_mul u.left v.left hq.le (hp.le.trans u.left),
    mul_le_mul u.right v.right v.last.le hp.le,?_⟩
  have hs := mul_nonneg (sub_pos.mpr hbc).le (mul_nonneg
    (sub_nonneg.mpr u.left) (sub_nonneg.mpr v.left))
  have ht := mul_nonneg (sub_pos.mpr hab).le (mul_nonneg
    (sub_nonneg.mpr u.right) (sub_nonneg.mpr v.right))
  have hu := mul_nonneg hq.le u.convex
  have hv := mul_nonneg hp.le v.convex
  unfold bend at *
  linarith only [hu,hv,hs,ht]

theorem Falling.gap {m : ℝ} (hab : a < b) (hbc : b < c) (h : c < m) :
    Falling a b c (fun t => m-t) := by
  refine ⟨sub_pos.mpr h,sub_le_sub_left hab.le _,sub_le_sub_left hbc.le _,?_⟩
  unfold bend
  exact le_of_eq (by ring)

theorem bend_add :
    bend a b c (fun t => f t+g t) = bend a b c f + bend a b c g := by
  unfold bend
  ring

theorem bend_scale (r : ℝ) :
    bend a b c (fun t => r*f t) = r*bend a b c f := by
  unfold bend
  ring

end
end SPR.N9.Chord12
