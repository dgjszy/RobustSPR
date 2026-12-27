import SPR.N8.Tail56.Height
import SPR.N8.Tail56.Window
import SPR.N8.Tail56.Near
import SPR.N8.Tail56.Factors

/-!
# Lower bounds on the derivative of the quadratic in each branch
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

theorem val_pos (B : Data) : 0 < B.L.val B.m :=
  pos_of_mul_pos_right (B.Rpos (B.lower_pos B.hm B.ml)) (sq_nonneg (B.m - B.τ))

include I in
theorem slowRate (hs : B.L.m * B.v ≤ B.L.p) (hm : 0 < B.H.eval B.m) (hl : 2 * B.m < B.l) :
    2 / (5 * w B) ≤ 2 * B.y / (B.m - B.y) + B.m * B.L.rate B.m - 1 := by
  have hd := val_pos B
  obtain ⟨P⟩ := I.projection
  obtain ⟨R⟩ := P.coords
  have hg := sub_pos.mpr B.ym
  have hw := wp B
  have hv := B.pm'
  have he := B.lpos
  rcases lt_or_ge B.L.p (B.v^2) with h|h
  · have hh : 1 < B.m*B.L.rate B.m := by
      rw [Twin.Pair.rate,← mul_div_assoc,lt_div_iff₀ hd]
      unfold Twin.Pair.val Twin.quad
      nlinarith only [h,pow_lt_pow_left₀ B.vm B.vpos.le (show (2:ℕ) ≠ 0 by decide)]
    have ht : 2/(5*w B) < 2*B.y/(B.m-B.y) := by
      rw [div_lt_div_iff₀ (by positivity) hg,w]
      field_simp
      linarith only [distance R hs hm]
    linarith only [ht,hh]
  · have hh := (center R hs h hl).trans B.vm
    have ha : 0 < B.m*B.L.rate B.m :=
      mul_pos hv (div_pos (mul_pos zero_lt_two (sub_pos.mpr hh)) hd)
    have ht : 2/w B < 2*B.y/(B.m-B.y) := by
      rw [div_lt_div_iff₀ hw hg,w]
      field_simp
      linarith only [near R hs hm h]
    have hh' : 2/(5*w B)+1 ≤ 2/w B := by
      field_simp
      linarith only [(wz B).trans (z1 B)]
    linarith only [ht,hh',ha]

end
end SPR.N8.Tail56
