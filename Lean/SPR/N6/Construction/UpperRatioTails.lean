import SPR.N6.Algebra.Tail.UpperRatio.FrequencySign
import SPR.N6.Algebra.Tail.UpperRatio.FrequencyBridge
import SPR.N6.Algebra.Tail.UpperRatio.RootScale
import SPR.N6.Construction.LowFirstCore

/-! The two sign theorems at the upper ratio use the original actual widths.
The frequency substitutions are polynomial, including at t=0, t=B, and t=b. -/
namespace SPR.N6
open Tail.UpperRatio
namespace OuterParameters

private theorem reconstruct_width (p : OuterParameters) (he : 0 < p.e) (hf : 0 < p.f)
    (hg : 0 < p.g) (h₁ : 0 ≤ p.width1) (h₂ : 0 ≤ p.width2) (h₃ : 0 ≤ p.width3) :
    widths p.A p.e p.f p.g p.x p.y p.z = ⟨1,p.A-p.a,p.C-p.c⟩ := by
  obtain ⟨_,_,_,hS,ha,hC⟩ := p.coordinates he hf hg h₁ h₂ h₃
  simp only [p.H_eq,p.dq_eq] at hS ha hC
  simp only [L, M, J, B, b, c] at hS ha hC ⊢
  dsimp only [widths]
  rw [Width.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · linear_combination hS
  · linear_combination p.A*hS-ha
  · linear_combination hC-(p.A+p.e+p.f+p.g)*hS

/-- The frequency coordinates and the physical band use the same ordered roots. -/
private def InBand (p : OuterParameters) (low : Bool) (t : ℝ) : Prop :=
  if low then 0 ≤ t ∧ t ≤ p.B else p.b ≤ t

private theorem unit_gap_sign (p : OuterParameters) (low order : Bool) (t k : ℝ)
    (hk : 0 ≤ k) (hek : p.e = if order then 1+k else 1)
    (hgk : p.g = if order then 1 else 1+k)
    (hA : 0 < p.A) (he : 0 < p.e) (hf : 0 < p.f) (hg : 0 < p.g)
    (hw₁ : 0 ≤ p.width1) (hw₂ : 0 ≤ p.width2) (hw₃ : 0 ≤ p.width3)
    (ht : p.InBand low t) :
    0 ≤ Tail.RootSource.core low p.a p.A p.B p.b p.c p.C ((p.e+p.f+p.g)/p.f) t := by
  obtain ⟨hx,hy,hz,_⟩ := p.coordinates he hf hg hw₁ hw₂ hw₃
  have hb : p.A+(p.e+p.f) = p.b := by dsimp [b,B]; ring
  have hc : p.A+(p.e+p.f+p.g) = p.c := by dsimp [c,b,B]; ring
  let u : ℝ := if low then t else 1
  let v : ℝ := if low then p.A+p.e-t else t-(p.A+(p.e+p.f))
  have huv : 0 ≤ u ∧ 0 ≤ v := by
    cases low <;> simp only [InBand, u, v, ite_true, Bool.false_eq_true, ite_false] at ht ⊢
    · exact ⟨zero_le_one, sub_nonneg.mpr (hb ▸ ht)⟩
    · exact ⟨ht.1,sub_nonneg.mpr ht.2⟩
  have hh := normalized_sign low order hA.le hk hf.le hx hy hz huv.1 huv.2
  simp only [← hek, ← hgk] at hh
  rw [p.reconstruct_width he hf hg hw₁ hw₂ hw₃] at hh
  have hid := frequency_identity low p.A p.e p.f p.g t (⟨1,p.A-p.a,p.C-p.c⟩ : Width ℝ)
  change 0 ≤ (quadratic low p.A p.e p.f p.g ⟨1,p.A-p.a,p.C-p.c⟩).eval _ _ at hh
  rw [hid] at hh
  simp only at hh
  rw [poleCore_eq_source low _ _ _ _ _ _ _ hf.ne', hb, hc, sub_sub_cancel,
    add_sub_cancel] at hh
  have hp : 0 < (if low then (p.A+p.e)^2 else 1 : ℝ) := by split <;> positivity
  exact (mul_nonneg_iff_of_pos_left (by positivity :
    0 < p.e*p.f^2*(p.e+p.f)*(p.e+p.f+p.g))).mp ((mul_nonneg_iff_of_pos_left hp).mp hh)

private theorem rescale_sign (p : OuterParameters) (low order : Bool) (t s k : ℝ)
    (hs : 0 < s) (hk : 0 ≤ k)
    (hek : s*p.e = if order then 1+k else 1) (hgk : s*p.g = if order then 1 else 1+k)
    (hA : 0 < p.A) (he : 0 < p.e) (hf : 0 < p.f) (hg : 0 < p.g)
    (hw₁ : 0 ≤ p.width1) (hw₂ : 0 ≤ p.width2) (hw₃ : 0 ≤ p.width3)
    (ht : p.InBand low t) :
    0 ≤ Tail.RootSource.core low p.a p.A p.B p.b p.c p.C ((p.e+p.f+p.g)/p.f) t := by
  let q := p.scaleRoots s
  obtain ⟨hB,hb,hc⟩ := p.scaled_inner s
  obtain ⟨h₁,h₂,h₃⟩ := p.scaled_widths s
  have hfreq : q.InBand low (s*t) := by
    cases low <;> simp only [q, InBand, ite_true, Bool.false_eq_true, ite_false, hB, hb] at ht ⊢
    · exact mul_le_mul_of_nonneg_left ht hs.le
    · exact ⟨mul_nonneg hs.le ht.1, mul_le_mul_of_nonneg_left ht.2 hs.le⟩
  have hh := q.unit_gap_sign low order (s*t) k hk hek hgk
    (mul_pos hs hA) (mul_pos hs he) (mul_pos hs hf) (mul_pos hs hg)
    (h₁ ▸ mul_nonneg hs.le hw₁) (h₂ ▸ mul_nonneg (sq_nonneg s) hw₂)
    (h₃ ▸ mul_nonneg (pow_nonneg hs.le 3) hw₃) hfreq
  have hm : (q.e+q.f+q.g)/q.f = (p.e+p.f+p.g)/p.f := by
    dsimp [q,scaleRoots]
    field_simp
  rw [hm] at hh
  dsimp only [q] at hh
  rw [hB,hb,hc] at hh
  change 0 ≤ Tail.RootSource.core low (s*p.a) (s*p.A) (s*p.B) (s*p.b) (s*p.c) (s*p.C) _ (s*t) at hh
  rw [core_scale] at hh
  exact (mul_nonneg_iff_of_pos_left (pow_pos hs 10)).mp hh

/-- Nonnegativity of the two original scalar cores on their closed frequency bands. -/
theorem upper_ratio_sign (p : OuterParameters) (low : Bool) (t : ℝ)
    (hA : 0 < p.A) (he : 0 < p.e) (hf : 0 < p.f) (hg : 0 < p.g)
    (hw₁ : 0 ≤ p.width1) (hw₂ : 0 ≤ p.width2) (hw₃ : 0 ≤ p.width3)
    (ht : if low then 0 ≤ t ∧ t ≤ p.B else p.b ≤ t) :
    0 ≤ Tail.RootSource.core low p.a p.A p.B p.b p.c p.C ((p.e+p.f+p.g)/p.f) t := by
  by_cases h : p.g ≤ p.e
  · apply p.rescale_sign low true t p.g⁻¹ ((p.e-p.g)/p.g) (inv_pos.mpr hg)
      (div_nonneg (sub_nonneg.mpr h) hg.le) _ _ hA he hf hg hw₁ hw₂ hw₃ ht
    · simp only [ite_true]; field_simp; ring
    · simp [hg.ne']
  · apply p.rescale_sign low false t p.e⁻¹ ((p.g-p.e)/p.e) (inv_pos.mpr he)
      (div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) he.le) _ _ hA he hf hg hw₁ hw₂ hw₃ ht
    · simp [he.ne']
    · simp only [Bool.false_eq_true,ite_false]; field_simp; ring

end OuterParameters
end SPR.N6
