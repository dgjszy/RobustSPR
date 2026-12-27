import SPR.N8.TailPeak.Universal
import SPR.N8.TailPeak.Sharp
import SPR.N8.TailPeak.Threshold

/-!
# The improved slope bound on either side of the intermediate cutoff
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test Test.Mode

private theorem floor_two {a : ℝ} (ha : 1 < a) (k : Mode) (hk : k ≠ slow) :
    2 ≤ U k a := by
  have ht : 0 < 2*a-1 := by linarith
  have hh : (U k a-2)*(2*a-1)^2 = 4*(a-1)^2*(2*(a-1)^2+2*(a-1)+1) := by
    rw [U,if_neg hk,f,if_neg hk,minimum]
    field_simp
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos ht)
  rw [hh]
  have := sub_pos.mpr ha
  positivity

private theorem large_a {a : ℝ} (ha : 3 / 2 ≤ a) (k : Mode) (hk : k ≠ slow) :
    5 / 2 ≤ g k a := by
  have ht : 0 < 2*a-1 := by linarith
  rw [g,f,if_neg hk]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 4*a-3 by linarith)]

theorem sharpCase (k : Mode) (hk : k ≠ slow)
    (h : P.L.p ≤ P.y ^ 2) (hm : -P.y ≤ P.L.m)
    (hl : P.j * P.t < P.h * P.l) : P.Conditions k := by
  obtain ⟨hf,hb⟩ := P.fullRates k hk h hm
  have hu := floor_two P.Ap k hk
  have hc : U k P.A < P.curve := by
    rw [U,if_neg hk]
    exact P.lowerCurve hf hb (by linarith only [(P.betweenF k).1])
  have hg : 2 ≤ g k P.A := by
    simpa [g,f,hk,show wide ≠ slow by decide] using Test.two P.Ap
  have hs : g k P.A < P.slope := by
    unfold g
    linarith only [P.lowerSlope,hf]
  refine ⟨?_,lt_of_lt_of_le zero_lt_two hu,hc,hg,hs,?_⟩
  · rcases le_total P.A (3/2) with h|h
    · exact (P.threshold (hg.trans_lt hs) (hu.trans_lt hc) h (Conditions.chord hl)).le
    exact (large_a h k hk).trans (hs.le.trans P.sg)
  · obtain ⟨hh,ht⟩ := P.range' P.hz
    refine (P.reduced (P.yh.trans hh).le ht.le h hm).trans_eq ?_
    rw [rate,if_neg hk,P.direct k hk,← div_pow,earlier]
    have := zero_lt_one.trans P.h1
    have := add_pos P.pos P.ypos
    congr 1
    field_simp; ring

end Point

end
end SPR.N8.TailPeak
