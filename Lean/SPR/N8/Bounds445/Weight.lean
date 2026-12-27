import SPR.N8.Bounds445.Orders

/-!
# Lower estimate for the first-root weight on all three ranges
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem weight₀' {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 ≤ (y - x) * (x * y - 1)) :
    (1 + x) ^ 2 / x ≤ (1 + y) ^ 2 / y := by
  rw [div_le_div_iff₀ hx hy]
  linarith only [hh]

theorem project₁ (P : Profile) (a : ℕ) (hp : 0 < val a)
    (he : 0 ≤ (P.χ - val a) * (val a * P.χ - 1)) :
    Lo (quot (sqL (unit + a)) a) ((1 + P.χ) ^ 2 / P.χ) :=
  (((Lo.one.add (Lo.self a)).square).div (Hi.self a) hp).to
    (weight₀' hp P.χp he)

include h

theorem weight : Lo b.weight ((1 + P.χ) ^ 2 / P.χ) := by
  unfold Cell.weight
  dsimp only
  rcases le_total unit b.q with he|he
  · rw [max_eq_left ((min_le_left _ _).trans he)]
    have ha := vone.ge.trans (vle.mpr he)
    exact project₁ P b.q (zero_lt_one.trans_le ha)
      (mul_nonneg (sub_nonneg.mpr h.q.le) (sub_nonneg.mpr
        (one_le_mul_of_one_le_of_one_le ha (ha.trans h.q.le))))
  rcases le_total b.Q unit with hf|hf
  · rw [min_eq_right hf, max_eq_right (h.q.ok h.Q)]
    have ha := (vle.mpr hf).trans_eq vone
    exact project₁ P b.Q (P.χp.trans_le h.Q.le)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.Q.le)
        (sub_nonpos.mpr (mul_le_one₀ ha P.χp.le (h.Q.le.trans ha))))
  · rw [min_eq_left hf, max_eq_right he]
    exact project₁ P unit (zero_lt_one.trans_eq vone.symm)
      (by rw [vone, one_mul]; exact mul_self_nonneg _)

theorem fraction : Lo (quot (unit - b.B) (unit - b.B + b.R))
    ((1 - P.G.b) / (P.G.s - P.G.b)) := by
  have ht := sub_pos.mpr P.G.bs
  apply lower (Lo.self (unit - b.B)) ((Hi.self (unit - b.B)).add h.R)
    (div_nonneg (sub_nonneg.mpr P.G.b1.le) ht.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  have hh := mul_le_mul_of_nonneg_right (h.B.comp P.G.b1.le).le P.rpos.le
  unfold Profile.r at hh ⊢
  linarith only [hh]

end Fits

end
end SPR.N8.Bounds445
