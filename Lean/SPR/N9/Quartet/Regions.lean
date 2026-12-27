import SPR.N9.Quartet.Back

/-!
# Coverage includes the junctions m = 2 and m = 2/7
-/

namespace SPR.N9.Quartet

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

namespace Seal


theorem large {x b w : ℝ} (hx : 2 ≤ x) (hb : 0 < b) (hw : 0 < w)
    (he : x ^ 2 * b < 1 + (b + w)) : 0 ≤ far x b w := by
  let t := (x ^ 2 - 1) * b / ((1 + w) - (x ^ 2 - 1) * b)
  have hh : 0 < (1 + w) - (x ^ 2 - 1) * b := by linarith only [he]
  have ht : 0 < t := div_pos (mul_pos (by nlinarith only [hx]) hb) hh
  have h₀ := read big_check (sub_nonneg.mpr hx) ht.le hw.le
  unfold big at h₀
  have h₁ := shift₀ (u := x) h₀ (by simp [N,value])
    (by simp [N,value,m,point])
  have hg : 0 < x ^ 2 - 1 := by nlinarith only [hx]
  have hv : value (point x t w) (m ^ 2 - N 1) = x ^ 2 - 1 := by
    change x ^ 2 - ((1 : ℕ) : ℝ) = _
    norm_num
  refine shift₁ (v := b) h₁ (by
    simpa [↓hv,N,value,g,point] using! mul_pos hg (add_pos zero_lt_one ht)) ?_
  simp only [↓hv,N,value,g,y,point,Nat.cast_one]
  unfold t
  field_simp
  ring

theorem low {x b w : ℝ} (hx : 0 < x) (hx' : x < 2)
    (hb : 0 < b) (hw : 0 < w) (he : b < x) : 0 ≤ near x b w := by
  let t := b / (x - b)
  let u := x / (2 - x)
  have ht : 0 < t := div_pos hb (sub_pos.mpr he)
  have hu : 0 < u := div_pos hx (sub_pos.mpr hx')
  have h₀ := read early_check hu.le ht.le hw.le
  unfold early at h₀
  have e : 2 * u = x * (1 + u) := by
    have hh := sub_pos.mpr hx'
    unfold u
    field_simp
    ring
  have h₁ := shift₀ (u := x) h₀ (by simpa [N,value,m,point] using add_pos zero_lt_one hu)
    (by simpa [N,value,m,point] using e)
  refine shift₁ (v := b) h₁ (by simpa [N,value,g,point] using add_pos zero_lt_one ht) ?_
  simp only [N,value,m,g,point,Nat.cast_one]
  have hh := sub_pos.mpr he
  unfold t
  field_simp
  ring

theorem high {x b w : ℝ} (hx : 2 / 7 ≤ x) (hx' : x < 2)
    (hw : 0 < w) (he : x ≤ b) : 0 ≤ near x b w := by
  let u := (7 * x - 2) / (14 - 7 * x)
  have hd : 0 < 14 - 7 * x := by linarith only [hx']
  have hu : 0 ≤ u := div_nonneg (by linarith only [hx]) hd.le
  have ht := sub_nonneg.mpr he
  have h₀ := read late_check hu ht hw.le
  unfold late at h₀
  have h₁ : 0 ≤ value (point u (b - x) w)
      (chart (target e₂ (m + g) (N 1)) (N 2 + N 14 * m) (N 7 + N 7 * m)) :=
    nonneg_of_mul_nonneg_left h₀ (by simp [N,value,g,point]; linarith only [he])
  have e : 2 + 14 * u = x * (7 + 7 * u) := by
    unfold u
    field_simp
    ring
  have h₂ := shift₀ (u := x) h₁ (by
    simpa [N,value,m,point] using (show 0 < 7 + 7 * u by positivity))
    (by simpa [N,value,m,point] using e)
  exact shift₁ (v := b) h₂ (by simp [N,value]) (by simp [N,value,m,g,point])

end Seal

end
end SPR.N9.Quartet

