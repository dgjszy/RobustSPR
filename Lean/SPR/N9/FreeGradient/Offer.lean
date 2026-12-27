import SPR.N9.FreeGradient.Affine

/-!
# Compare a signed credit with its two separately rounded positive parts
-/

noncomputable section
namespace SPR.N9.FreeGradient
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
open FreeCells
variable {j : Head} {y : Prices}
open FreeRates
variable {z : Slope}

variable {i : ℕ}

theorem credit (h : Fits v t) (u : Second p t) (s : Sixth z t) (i : ℕ) :
    t.S * (1 - val i * t.paid) ≤ val (mulU v.S (scale - mulD i z.paid))-
      val (mulD p.s (mulD i z.paid - scale)) := by
  have hh := prod_lower (le_refl (val i)) s.paid
  have he := mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) t.sp.le
  have hx := prod_lower u.s (le_refl (val (mulD i z.paid - scale)))
  have hy := prod_upper h.S le_rfl (nn (scale - mulD i z.paid))
  refine he.trans ?_
  have ht := signed scale (mulD i z.paid)
  rw [unit] at ht
  rw [← ht,mul_sub]
  exact sub_le_sub hy hx

theorem pay_signed (h : Fits v t) (u : Second p t) (s : Sixth z t) :
    t.adjusted * (1 - t.S) ≤ val (mulU z.plus (scale - p.s)) - val (mulD z.minus (scale - v.S)) := by
  refine (mul_le_mul_of_nonneg_right s.adj (sub_nonneg.mpr t.so.le)).trans ?_
  rw [sub_mul]
  exact sub_le_sub (prod_upper le_rfl (diff_upper unit.ge u.s) (sub_nonneg.mpr t.so.le))
    (prod_lower le_rfl (diff_lower unit.le h.S t.so.le))

theorem offer_upper (h : Fits v t) (u : Second p t) (s : Sixth z t) (i : ℕ) :
    offer t (val i) ≤ val (FreeCalc.num v p z i) := by
  unfold offer FreeCalc.num
  dsimp only
  rw [Dyadic.sub,sum,sum]
  exact le_max_of_le_right (by linarith only [credit h u s i,pay_signed h u s])

theorem gap_lower (s : Sixth z t) (hz : val z.plus ≤ val (z.gs + z.minus)) :
    val (z.gs + z.minus - z.plus) ≤ t.g - t.adjusted := by
  rw [Dyadic.sub,max_eq_right (sub_nonneg.mpr hz),sum]
  linarith only [s.gs,s.adj]

theorem den_lower (h : Fits v t) (b : Third a t) (s : Sixth z t)
    (hz : val z.plus ≤ val (z.gs + z.minus)) (hi : val i ≤ 1) :
    val (FreeCalc.den v a z i) ≤ strip t (val i) :=
  addL (prod_lower (gap_lower s hz) (diff_lower unit.le le_rfl hi))
    (prod_lower s.gs (ratio_lower (prod_lower le_rfl b.ch) (diff_upper unit.ge h.d)
      (sub_pos.mpr t.Do)))


end SPR.N9.FreeGradient
end
