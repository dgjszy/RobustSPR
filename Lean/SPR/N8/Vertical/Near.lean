import SPR.N8.Vertical.Ratio
import SPR.N8.Vertical.Left

/-!
# Exploiting a small late radius

Both copies of the same affine factor are used, cancelling one power of
the original pole factor and one power of the moving denominator.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt product_less)
open Projection

namespace Scale

variable (F : Scale)

private theorem shorten {i o a l r k x y e q : ℝ} (hi : 1 ≤ i)
    (hp : 0 ≤ o * a * l * y ^ 3) (hd : 0 < r * y) (he : 0 ≤ q * x ^ 2 * e ^ 2)
    (hk : k ^ 2 * x ≤ r * y)
    (h : i * o * a * l * r * y ^ 4 < q * k ^ 2 * x ^ 3 * e ^ 2) :
    o * (a * l) * y ^ 3 < q * x ^ 2 * e ^ 2 := by
  apply lt_of_mul_lt_mul_right _ hd.le
  have ht := mul_le_mul_of_nonneg_left hk he
  have hu := le_mul_of_one_le_left (mul_nonneg hp hd.le) hi
  rw [← mul_assoc o]
  apply lt_of_le_of_lt hu
  apply lt_of_lt_of_le _ ht
  convert h using 1 <;> ring

theorem near_window (hn : F.C.n ≤ 1) (hg : F.C.g ≤ 1)
    {l : ℝ} (hl : 0 < l) (ht : l < 1) :
    (1 + F.O * (F.x * l)) * ((1 - l) * (1 - F.a)) * (1 + F.x * l) ^ 3 <
      ((1 - F.a * l) * (1 - F.η * l)) ^ 2 * (1 + F.x) ^ 2 * (1 + F.C.e * (F.x * l)) ^ 2 := by
  have h_0 := F.kp
  have h_1 := F.sp
  have h_2 := F.xp
  have h_3 := F.IP
  have h_4 := F.PP
  have h_5 := F.OP
  have h_6 := F.rp
  have hx := sub_pos.mpr ht
  have ha := sub_pos.mpr F.at'
  have hv := F.left_bound (mul_le_of_le_one_right F.sp.le hn)
    (mul_le_of_le_one_right F.sp.le hg) hl.le ht
  have h₁ : (F.k+F.s*l)^2*(1+F.x) ≤ (F.k+l)*(F.k+F.r)*(1+F.x*l) := by
    have h₂ : F.k+F.s*l ≤ F.k+l := by linarith only [mul_lt_of_lt_one_left hl F.st]
    have he := mul_le_mul h₂ (add_le_add_right (F.sh.trans F.hr).le F.k)
      (by positivity) (by positivity)
    unfold x
    field_simp
    exact he
  have hp : 1 ≤ (1+F.I*(F.x*l))*(1+F.P*F.x) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [mul_pos F.IP (mul_pos F.xp hl)])
      (by linarith only [mul_pos F.PP F.xp])
  refine shorten hp (by positivity) (by positivity) (by positivity) h₁ ?_
  rw [← mul_assoc _ (F.k+l) (F.k+F.r)]
  exact hv

end Scale

end
end SPR.N8.Vertical
