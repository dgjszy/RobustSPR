import SPR.N9.Initial.Estimate
import SPR.N9.Return.Pair

/-!
# Two real positions control a sum, a product and a falling increment
-/

namespace SPR.N9.Initial

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)



open Ratio

/-- Consequences of the two contacts before the first inner weak pole.
The same L is used at the central and initial readings. -/
structure Front (F : Data) where
  b : ℝ
  ab : F.a < b
  bc : b < F.c
  sum : F.a + b < F.v
  prod : F.τ * F.y < F.a * b
  fall : F.L.val b * (F.y - b) < F.L.val F.a * (F.y - F.a)

theorem read {a b τ y i v : ℝ} {L : Pair} (hp : 0 < τ) (ha : τ < a) (hb : a < b)
    (hi : b < i) (hv : i < v) (hy : v < y) (hm : L.m < 0)
    (h₁ : step a b τ + step a b y + changeLog (L.val a) (L.val b) < step a b 0)
    (h₂ : changeLog (L.val a) (L.val b) < step a b 0 + step a b i) :
    a + b < v ∧ τ * y < a * b ∧ L.val b * (y - b) < L.val a * (y - a) := by
  have ap := hp.trans ha
  have bp := ap.trans hb
  have by' := hi.trans (hv.trans hy)
  obtain ⟨hl,hh⟩ := Head11.inc hm ap hb
  have he : 0 < changeLog (L.val a) (L.val b) :=
    sub_pos.mpr (Real.log_lt_log hl hh)
  have hs := he.trans h₂
  have hw := step_left hb hp ha
  refine ⟨?_,?_,?_⟩
  · rw [step,step,sub_zero,sub_zero,← neg_sub i a,← neg_sub i b,change_neg,
      ← change_mul ap.ne' bp.ne' (sub_pos.mpr (hb.trans hi)).ne' (sub_pos.mpr hi).ne'] at hs
    have h := (Real.log_lt_log_iff (mul_pos ap (sub_pos.mpr (hb.trans hi)))
      (mul_pos bp (sub_pos.mpr hi))).mp (sub_pos.mp hs)
    apply lt_of_lt_of_le _ hv.le
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hb).le
    linarith only [h]
  · by_contra! h
    have hτ := sub_pos.mpr ha
    have hb' := sub_pos.mpr (ha.trans hb)
    have hc := sub_pos.mpr by'
    have hd := sub_pos.mpr (hb.trans by')
    have ht : step a b τ + step a b y < step a b 0 := by linarith only [h₁,he]
    rw [step,step,← neg_sub y a,← neg_sub y b,change_neg,
      ← change_mul hτ.ne' hb'.ne' hd.ne' hc.ne',step,sub_zero,sub_zero] at ht
    have hg := Real.log_le_log (mul_pos bp (mul_pos hτ hd))
      (show b * ((a - τ) * (y - a)) ≤ a * ((b - τ) * (y - b)) by
        linarith only [mul_nonneg (sub_pos.mpr hb).le (sub_nonneg.mpr h)])
    rw [Real.log_mul bp.ne' (mul_pos hτ hd).ne',Real.log_mul ap.ne' (mul_pos hb' hc).ne'] at hg
    unfold changeLog at ht
    linarith only [ht,hg]
  · have h : step a b y + changeLog (L.val a) (L.val b) < 0 := by linarith only [hw,h₁]
    rw [step,← neg_sub y a,← neg_sub y b,change_neg,add_comm,← change_mul hl.ne'
      (hl.trans hh).ne' (sub_pos.mpr (hb.trans by')).ne' (sub_pos.mpr by').ne'] at h
    exact (Real.log_lt_log_iff (mul_pos (hl.trans hh) (sub_pos.mpr by'))
      (mul_pos hl (sub_pos.mpr (hb.trans by')))).mp (sub_neg.mp h)

end
end SPR.N9.Initial

