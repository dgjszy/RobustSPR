import SPR.N8.Stack.Raise

/-!
# Spreading a pair of rates before using the tangent comparison
-/

namespace SPR.N9.Shoulder

noncomputable section


open SPR.N8.Stack.Secant

variable {a b c u v w t : ℝ}

theorem spread_same (ht : 0 < t) (ha : 0 < a)
    (hc : 0 < c) (ho : b ≤ a) (hu : a ≤ u) (hv : 0 ≤ v)
    (he : a + b = u + v) (h : wins t (size a b c) (prod a b c t)) :
    wins t (size u v c) (prod u v c t) := by
  have hp := ha.trans_le hu
  have hm : (1 + v * t) * (1 + u * t) ≤ (1 + b * t) * (1 + a * t) := by
    have hh : u * v ≤ a * b := by
      linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (ho.trans hu)),
        congrArg (fun z => u * z) he]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg t),
      congrArg (fun z => z * t) he]
  have hd : prod u v c t ≤ prod a b c t := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2)
      (show 0 ≤ 1 + c * t by positivity)
    unfold prod
    linarith only [hh]
  unfold wins size at h ⊢
  rw [← he]
  rcases le_total 0 (1 + (1 - (2 * (a + b) + c)) * t) with hl|hl
  · exact (mul_le_mul_of_nonneg_left hd hl).trans_lt h
  exact (mul_nonpos_of_nonpos_of_nonneg hl (by unfold prod; positivity)).trans_lt
    (add_pos one_pos ht)

/-- Only the larger rate and the sum must increase. -/
theorem spread (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ho : b ≤ a) (hu : a ≤ u) (hv : 0 < v)
    (he : a + b ≤ u + v) (hw : c ≤ w) (hp : 1 < size a b c)
    (h : wins t (size a b c) (prod a b c t)) :
    wins t (size u v w) (prod u v w t) := by
  let r := min u (a + b)
  have hr : a ≤ r := le_min hu (le_add_of_nonneg_right hb.le)
  have hs : 0 ≤ a + b - r := sub_nonneg.mpr (min_le_right _ _)
  have hv' : a + b - r ≤ v := by
    rw [sub_le_iff_le_add',← sub_le_iff_le_add]
    exact le_min (sub_le_iff_le_add.mpr he) (sub_le_self _ hv.le)
  have hh := spread_same ht ha hc ho hr hs (show a + b = r + (a + b - r) by ring) h
  refine lift ht (ha.le.trans hr) hs hc.le (min_le_left _ _) hv' hw ?_ hh
  unfold size at hp ⊢
  linarith only [hp]
end
end SPR.N9.Shoulder

