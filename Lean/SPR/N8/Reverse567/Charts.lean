import SPR.N8.Reverse567.Short0
import SPR.N8.Reverse567.Short1
import SPR.N8.Reverse567.Short2
import SPR.N8.Reverse567.Short3
import SPR.N8.Reverse567.Long0
import SPR.N8.Reverse567.Long1

/-!
# Cover the required domains of the six scalar charts
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

variable {e D t C w : ℝ}

theorem signLongLow (he : 0 < e) (he' : e < 1) (hd : 0 ≤ D) : 0 ≤ longLow e D := by
  have h := sub_pos.mpr he'
  let x := e/(1-e)
  have hx : 0 ≤ x := (div_pos he h).le
  have h₁ : x/(1+x) = e := by
    rw [div_eq_iff (by positivity : 1+x ≠ 0)]
    unfold x
    field_simp
    ring
  simpa only [h₁] using checkLong0 hx hd

theorem signLongHigh (ht : 0 < t) (ht' : t < 3) (hd : 0 ≤ D) : 0 ≤ longHigh t D := by
  have h := sub_pos.mpr ht'
  let x := t/(3-t)
  have hx : 0 ≤ x := (div_pos ht h).le
  have h₁ : 3*x/(1+x) = t := by
    rw [div_eq_iff (by positivity : 1+x ≠ 0)]
    unfold x
    field_simp
    ring
  simpa only [h₁] using checkLong1 hx hd

private theorem split (hw : 0 < w) (hw' : w < 1) (k : ℝ) :
    (∃ z, 0 ≤ z ∧ k / (8 + 8 * z) = w) ∨
    (∃ z, 0 ≤ z ∧ (k + 8 * z) / (8 + 8 * z) = w) := by
  rcases le_total (8*w) k with h|h
  · let z := (k-8*w)/(8*w)
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr h) (by positivity)
    refine .inl ⟨z,hz,?_⟩
    rw [div_eq_iff (by positivity : 8+8*z ≠ 0)]
    unfold z
    field_simp
    ring
  · have hpos := sub_pos.mpr hw'
    have ha : 0 < 8-8*w := by linarith
    let z := (8*w-k)/(8-8*w)
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr h) ha.le
    refine .inr ⟨z,hz,?_⟩
    rw [div_eq_iff (by positivity : 8+8*z ≠ 0)]
    unfold z
    field_simp
    ring

private theorem between (hc : 0 < C) (hc' : C < 1) : ∃ y, 0 ≤ y ∧ y / (1 + y) = C := by
  have h := sub_pos.mpr hc'
  let y := C/(1-C)
  have hy : 0 ≤ y := (div_pos hc h).le
  refine ⟨y,hy,?_⟩
  rw [div_eq_iff (by positivity : 1+y ≠ 0)]
  unfold y
  field_simp
  ring

theorem signShortLow (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < C) (hc' : C < 1)
    (hw : 0 < w) (hw' : w < 1) : 0 ≤ shortLow t C w := by
  let x := (1-t)/t
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht') ht.le
  have h₁ : 1/(1+x) = t := by
    rw [div_eq_iff (by positivity : 1+x ≠ 0)]
    unfold x
    field_simp
    ring
  obtain ⟨y,hy,he⟩ := between hc hc'
  rcases split hw hw' 5 with ⟨z,hz,hw⟩|⟨z,hz,hw⟩
  · simpa only [h₁,he,hw] using checkShort0 hx hy hz
  · simpa only [h₁,he,hw] using checkShort1 hx hy hz

theorem signShortHigh (ht : 1 ≤ t) (ht' : t < 4) (hc : 0 < C) (hc' : C < 1)
    (hw : 0 < w) (hw' : w < 1) : 0 ≤ shortHigh t C w := by
  have ha := sub_pos.mpr ht'
  let x := (t-1)/(4-t)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht) ha.le
  have h₁ : (1+4*x)/(1+x) = t := by
    rw [div_eq_iff (by positivity : 1+x ≠ 0)]
    unfold x
    field_simp
    ring
  obtain ⟨y,hy,he⟩ := between hc hc'
  rcases split hw hw' 3 with ⟨z,hz,hw⟩|⟨z,hz,hw⟩
  · simpa only [h₁,he,hw] using checkShort2 hx hy hz
  · simpa only [h₁,he,hw] using checkShort3 hx hy hz

end
end SPR.N8.Reverse567
