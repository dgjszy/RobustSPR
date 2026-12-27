import SPR.N9.Short66.Wedge

/-!
# A common lower comparison on the two short windows
-/
namespace SPR.N9.Short66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

open Set

theorem checked (s : Zone) {z t : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) : 0 ≤ quadratic s z t := by
  rcases le_total t z with h|h
  · have h₀ := (wedge_nn s ⟨hz.le,hz'⟩
      ⟨(div_pos ht hz).le,(div_le_one hz).mpr h⟩).1
    rwa [mul_div_cancel₀ _ hz.ne'] at h₀
  have h₀ := (wedge_nn s ⟨ht.le,ht'⟩
    ⟨(div_pos hz ht).le,(div_le_one ht).mpr h⟩).2
  rwa [mul_div_cancel₀ _ ht.ne'] at h₀

def root (z : ℝ) := (1+z+z^2)/(1+z)
def price (z l y : ℝ) :=
  (root z*y)*(root z*y-z*y^2*l*(1+z*y*l/(2*(1+z))))

theorem root_pos {z : ℝ} (hz : 0 < z) : 0 < root z := by unfold root; positivity

theorem localPrice (s : Zone) {z y l : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hy : 0 < y) (hl : 0 < l) (hr : l*y*root z ≤ 1)
    (h₁ : l*9 ≤ width s) (h₂ : y ≤ threshold s) : discount s l y ≤ price z l y := by
  have hd : 0 < 1+z := by positivity
  have h (a b : ℝ) (hb : 0 < b) (he : a = l*y*b)
      (hq : 0 ≤ 10*(1+z+z^2)^2*b^2-10*(1+z+z^2)*(1+z)*z*a*b-
        5*(1+z+z^2)*z^2*a^2-(1+z)^2*(10*b^2-(loss s:ℝ)*a^2)) :
      discount s l y ≤ price z l y := by
    rw [he] at hq
    unfold price root discount
    field_simp
    apply le_of_mul_le_mul_left _ (pow_pos hb 2)
    linarith only [hq]
  cases s with
  | seven =>
    norm_num [width] at h₁
    norm_num [threshold,rank] at h₂
    have ht : l*y*63/40 ≤ 1 := by
      linarith only [mul_le_mul h₁ h₂ hy.le (by norm_num)]
    have he := checked .seven hz hz' (by positivity : 0 < l*y*63/40) ht
    simp only [quadratic,N,pair,Nat.cast_ofNat,Nat.cast_one] at he
    apply h _ 63 (by norm_num) _ he
    ring
  | six =>
    have he := checked .six hz hz' (mul_pos (mul_pos hl hy) (root_pos hz)) hr
    simp only [quadratic,N,pair,Nat.cast_ofNat,Nat.cast_one] at he
    apply h _ _ (by positivity) _ he
    unfold root
    field_simp

end
end SPR.N9.Short66
