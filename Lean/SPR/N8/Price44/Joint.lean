import SPR.N8.Price44.Rational

/-!
# A shared factor in a relative distance and its denominator
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

theorem relative {x y t : ℝ} {a b : Fr} (hx : Hi a x) (hy : Hi b y)
    (ht : 0 < t) (h1 : t < 1) (hx1 : x ≤ 1) (he : t * (1 - (1 - x) * y) = x * y) :
    Hi (a*b/(1-(1-a)*b)) t := by
  refine ⟨ht.le,?_⟩
  change t*(↑(a.d*b.d*(1*(1*a.d*b.d)-(1*a.d-a.n*1)*b.n*1)):ℝ) ≤
    (↑(a.n*b.n*(1*(1*a.d*b.d))):ℝ)
  simp only [one_mul,mul_one]
  have hp := hx.nn
  have hq := hy.nn
  by_cases ha : a.n ≤ a.d
  · by_cases hb : (a.d-a.n)*b.n ≤ a.d*b.d
    · rw [Nat.cast_mul,Nat.cast_sub hb,Nat.cast_mul (a.d-a.n),Nat.cast_sub ha]
      push_cast
      have hs := mul_le_mul_of_nonneg_right hy.le
        (show 0 ≤ t*a.d+(1-t)*a.n by have := sub_pos.mpr h1; positivity)
      have hh := mul_le_mul_of_nonneg_right hx.le
        (show 0 ≤ (1-t)*y*b.d by have := sub_pos.mpr h1; positivity)
      have hk := congrArg (fun z => z*(↑a.d:ℝ)*b.d) he
      dsimp only at hk
      have hf : t*((a.d:ℝ)*b.d-(a.d-a.n)*b.n) ≤ (a.n:ℝ)*b.n := by
        linarith only [hs,hh,hk]
      linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ (a.d:ℝ)*b.d by positivity)]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hb),mul_zero,Nat.cast_zero,mul_zero]
      positivity
  · have hl : (a.d:ℝ) ≤ a.n := by exact_mod_cast (le_of_not_ge ha)
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge ha),zero_mul,Nat.sub_zero]
    push_cast
    have hty : t ≤ y := by
      by_contra! hf
      linarith only [he,mul_nonneg (mul_nonneg (sub_nonneg.mpr hx1) hq) (sub_pos.mpr h1).le,hf]
    have hs := mul_le_mul hl ((mul_le_mul_of_nonneg_right hty (by positivity : (0:ℝ) ≤ b.d)).trans
      hy.le) (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ (a.d:ℝ)*b.d by positivity)]

end Test

end
end SPR.N8.Price44
