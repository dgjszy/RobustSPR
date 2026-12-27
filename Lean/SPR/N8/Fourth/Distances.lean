import SPR.N8.Fourth.Window

/-!
# The physical fourth-cell reading in normalized distances
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open Horizontal

variable {S Q : ℝ[X]} (P : Horizontal.Data S Q)

open Middle

theorem norm_end (h : EndBound P.toLayout) :
    let L := P.w-P.c
    1 / (1 + P.c / L) + 1 / (1 + (P.c - P.α) / L) + 1 + 1 / (1 - (P.u - P.c) / L) <
      2 / (1 + (P.c - P.a) / L) + 2 / (1 + (P.c - P.b) / L) := by
  let L := P.w-P.c
  have hL := sub_pos.mpr P.cw
  have he (x : ℝ) : 1+(P.c-x)/L = (P.w-x)/L := by
    unfold L
    field_simp
    ring
  have ht : 1+P.c/L = P.w/L := by simpa using he 0
  have hu : 1-(P.u-P.c)/L = (P.w-P.u)/L := by
    rw [sub_eq_add_neg,← neg_div,neg_sub,he]
  change 1/(1+P.c/L)+_+_+_ < _
  rw [ht,he,hu,he,he]
  unfold EndBound at h
  have hh := mul_lt_mul_of_pos_left h hL
  have rewrite₁ (a b : ℝ) : a/(b/L) = L*(a/b) := by rw [div_div_eq_mul_div]; ring
  rw [rewrite₁,rewrite₁,rewrite₁,rewrite₁,rewrite₁]
  change _ + _ + _ + _ < _
  unfold L
  linear_combination hh + (div_self hL.ne').symm

theorem norm_value {t : ℝ} (hc : P.c < t) (hd : t < P.d) (hz : S.eval t = 0) :
    let L := P.w-P.c
    value ((P.c - P.a) / L) ((P.c - P.b) / L) ((P.d - P.c) / L) ((P.y - P.c) / L) ((P.j - P.c) / L)
      ((t - P.c) / L) = L * g P.D t := by
  have hp := sub_pos.mpr P.cw
  have hi : 1-(t-P.c)/(P.w-P.c) = (P.w-t)/(P.w-P.c) := by field_simp; ring
  have he (x : ℝ) : (t-P.c)+(P.c-x) = t-x := by ring
  have hf (x : ℝ) : (x-P.c)-(t-P.c) = x-t := by ring
  dsimp only
  rw [Touch.contact P hc hd hz,value,hi]
  simp only [← add_div,← sub_div,he,hf,div_div_eq_mul_div]
  ring

theorem norm_price :
    let L := P.w-P.c
    let s := Real.sqrt (P.w-P.d)/Real.sqrt L
    (1 + s) ^ 2 < P.toLayout.first / L := by
  have hl := sub_pos.mpr P.cw
  have hs := Real.sqrt_pos.2 hl
  have h₁ := Real.sqrt_le_sqrt (sub_le_sub_right P.wy.le P.c)
  have h₂ := Real.sqrt_le_sqrt (sub_le_sub_right P.wy.le P.d)
  have he := (pow_le_pow_left₀ (by positivity) (add_le_add h₁ h₂) 2).trans_lt P.bound
  dsimp only
  rw [show 1 + Real.sqrt (P.w-P.d)/Real.sqrt (P.w-P.c) =
    (Real.sqrt (P.w-P.c)+Real.sqrt (P.w-P.d))/Real.sqrt (P.w-P.c) by
      rw [add_div,div_self hs.ne'],div_pow,Real.sq_sqrt hl.le]
  exact (div_lt_div_iff_of_pos_right hl).mpr he

end
end SPR.N8.Fourth
