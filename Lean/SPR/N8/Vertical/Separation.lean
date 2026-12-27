import SPR.N8.Vertical.Test

/-!
# First root separation in the reversed chart

Comparing with two straight factors gives a late radius beyond b.
If the early centre were nonpositive the two affine roots could be
made identical, violating the same comparison.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Twin

namespace Sheets

variable {S Q : ℝ[X]} (P : Sheets S Q)

theorem radius_bound (B : Pair) (t : ℝ) (ht : 0 ≤ t) :
    (Real.sqrt B.p - t) ^ 2 ≤ B.val t := by
  have hm : B.m ≤ Real.sqrt B.p := by
    rcases le_total 0 B.m with h|h
    · exact (Real.le_sqrt h B.pp.le).mpr (B.bound h)
    · exact h.trans (Real.sqrt_nonneg _)
  unfold Pair.val quad
  rw [sub_sq,Real.sq_sqrt B.pp.le]
  linarith only [mul_le_mul_of_nonneg_right hm ht]

theorem late_radius : P.b ^ 2 < P.M.p := by
  by_contra! hh
  have hl := P.order.trans hh
  have h₁ := (Real.sqrt_le_iff).mpr ⟨P.bp.le,hl⟩
  have h₂ := (Real.sqrt_le_iff).mpr ⟨P.bp.le,hh⟩
  apply P.reject (s := 1) (Real.sq_sqrt P.L.pp.le) (Real.sq_sqrt P.M.pp.le)
    (Real.sqrt_pos.mpr P.L.pp) (Real.sqrt_pos.mpr P.M.pp)
    (by simpa only [one_mul] using radius_bound P.L) (radius_bound P.M)
  · rw [one_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₁) (sub_nonpos.mpr h₂)
  · rw [one_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h₁.trans P.bw.le))
      (sub_nonpos.mpr (h₂.trans P.bw.le))

theorem early_center : 0 < P.L.m := by
  by_contra! hm
  let a := Real.sqrt P.L.p
  let b := Real.sqrt P.M.p
  let s := a/b
  have ha : 0 < a := Real.sqrt_pos.mpr P.L.pp
  have hb : 0 < b := Real.sqrt_pos.mpr P.M.pp
  have hs : 0 < s := div_pos ha hb
  have ht : s ≤ 1 := (div_le_one hb).mpr (Real.sqrt_le_sqrt P.order)
  have he (t : ℝ) (hp : 0 ≤ t) : (a-s*t)^2 ≤ P.L.val t := by
    have h₁ := mul_nonneg ha.le (mul_nonneg hs.le hp)
    have h₂ := pow_le_pow_left₀ (mul_nonneg hs.le hp) (mul_le_of_le_one_left hp ht) 2
    unfold Pair.val quad
    rw [sub_sq,show a^2 = P.L.p from Real.sq_sqrt P.L.pp.le]
    linarith only [h₁,h₂,mul_nonpos_of_nonpos_of_nonneg hm hp]
  have hn (t : ℝ) : 0 ≤ (a-s*t)*(b-t) := by
    rw [show a-s*t = s*(b-t) by rw [mul_sub,show s*b = a from div_mul_cancel₀ _ hb.ne'],
      mul_assoc,← pow_two]
    positivity
  exact P.reject (Real.sq_sqrt P.L.pp.le) (Real.sq_sqrt P.M.pp.le)
    ha hb he (radius_bound P.M) (hn _) (hn _)

end Sheets

end
end SPR.N8.Vertical
