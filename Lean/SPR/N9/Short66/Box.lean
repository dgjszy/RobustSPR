import SPR.N9.Short66.Recover

/-!
# The endpoint comparison on each of the two physical boxes
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

open Set

theorem findY (s : Zone) {l y : ℝ} (hl : l ≤ 1)
    (h₁ : 5/(2*rank s-5*l) ≤ y) (h₂ : y ≤ threshold s) :
    ∃ x ∈ Icc (0:ℝ) 1, numerator s l x = y*denominator s l := by
  let m : ℝ := rank s
  have hm := rank_pos s
  have hd : 0 < m-5*l := by unfold m; cases s <;> norm_num [rank] <;> linarith
  have hh : 0 < 2*m-5*l := by linarith
  rw [div_le_iff₀ hh] at h₁
  rw [threshold,le_div_iff₀ hm] at h₂
  refine ⟨(y*denominator s l-5*m)/(5*(m-5*l)),⟨?_,?_⟩,?_⟩
  · apply div_nonneg _ (by positivity)
    unfold denominator m
    linarith only [mul_le_mul_of_nonneg_left h₁ hm.le]
  · rw [div_le_iff₀ (by positivity)]
    unfold denominator m
    unfold m at hh
    linarith only [mul_le_mul_of_nonneg_right h₂ hh.le]
  · change 5*(m+_*(m-5*l)) = _
    field_simp
    ring

theorem endpoint (s : Zone) (t : Bool) {l y n p v : ℝ}
    (hl : 0 < l) (hl₁ : l ≤ 1) (hl₂ : l*9 ≤ width s)
    (hy : 0 < y) (hy₀ : 5/(2*rank s-5*l) ≤ y) (hy₁ : y ≤ threshold s)
    (hn : 0 < n) (hn₁ : n ≤ l) (hp : 0 ≤ p) (hp₁ : p ≤ n)
    (hv : 0 ≤ v) (hv' : v*8 ≤ 9) (hc : 0 ≤ allowance s l y n p v) :
    let c := allowance s l y n p v
    variableCost l n p v (boost y p v) c (if t then v*c else 0) ≤ discount s l y := by
  obtain ⟨x,hx,h⟩ := findY s hl₁ hy₀ hy₁
  have hz : n/l ∈ Icc (0:ℝ) 1 := ⟨(div_pos hn hl).le,(div_le_one hl).mpr hn₁⟩
  have hk : p/n ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hp hn.le,(div_le_one hn).mpr hp₁⟩
  have hs := nonneg s t hl.le hl₂ hx hz hk hv hv'
  have hp₀ : 0 ≤ l*(n/l)*(p/n) := by
    rwa [mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hn.ne']
  have ht : l*(n/l)*(p/n) ≤ l*(n/l) := by
    rwa [mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hn.ne']
  rw [recover s t hy h hp₀ ht hv] at hs
  have he := nonneg_of_mul_nonneg_right hs (weight_pos s hl₁ hy h hp₀ ht hv)
  rw [mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hn.ne'] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (le_trans (mul_nonneg (multiplier_nn s t hz hk hv hv') hc)
      (sub_nonneg.mp he)) (by norm_num : (0:ℝ) < 9000))

end
end SPR.N9.Short66
