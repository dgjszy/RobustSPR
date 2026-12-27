import SPR.N9.Separated.Family

/-!
# Uniform positivity near the two limiting sides of the square

The continuously varying coefficient row is carried along in the same
compact space as both frequency coordinates. No frequency interval is
discarded.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

def unit (t : ℝ) := t / (1 + t)

theorem unit_mem {t : ℝ} (ht : 0 ≤ t) : unit t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ht (by linarith), (div_le_iff₀ (show 0 < 1 + t by linarith)).mpr (by linarith)⟩

theorem back {x : ℝ} (hx : 0 ≤ x) (hl : x < 1) :
    ∃ t : ℝ, 0 ≤ t ∧ unit t = x := by
  refine ⟨x / (1 - x), div_nonneg hx (sub_nonneg.mpr hl.le), ?_⟩
  have hp := sub_pos.mpr hl
  have hh : 1 + x / (1 - x) = 1 / (1 - x) := by field_simp; ring
  unfold unit
  rw [hh]
  field_simp

private theorem spread {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    (1 - unit t) * unit (h * t) ≤ h := by
  have h₀ := unit_mem ht
  have h₁ := unit_mem (mul_nonneg hh ht)
  have he : (1 - unit t) * unit (h * t) = h * unit t * (1 - unit (h * t)) := by
    have hv : 0 < 1 + h * t := by positivity
    have hu : 0 < 1 + t := by positivity
    unfold unit
    field_simp
    ring
  rw [he]
  exact (mul_le_of_le_one_right (mul_nonneg hh h₀.1) (sub_le_self _ h₁.1)).trans
    (mul_le_of_le_one_right hh h₀.2)

/-- A rectangle of sources and the two compactified frequencies. -/
def domain (K : RawBox 9) : Set (Vec × ℝ × ℝ) :=
  Icc K.lower K.upper ×ˢ Icc 0 1 ×ˢ Icc 0 1

theorem uniform_square {P : Vec → ℝ → ℝ → ℝ}
    (hc : Continuous fun p : Vec × ℝ × ℝ ↦ P p.1 p.2.1 p.2.2)
    (hl : ∀ v ∈ Icc K.lower K.upper, ∀ x ∈ Icc (0 : ℝ) 1, x < 1 → 0 < P v x 0)
    (hr : ∀ v ∈ Icc K.lower K.upper, ∀ y ∈ Icc (0 : ℝ) 1, 0 < P v 1 y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      ∀ v ∈ Icc K.lower K.upper, ∀ t : ℝ, 0 ≤ t → 0 < P v (unit t) (unit (h * t)) := by
  let bad := domain K ∩ {p : Vec × ℝ × ℝ | P p.1 p.2.1 p.2.2 ≤ 0}
  let gap (p : Vec × ℝ × ℝ) := (1 - p.2.1) * p.2.2
  have hd : IsCompact (domain K) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hb : IsCompact bad := hd.inter_right (isClosed_le hc continuous_const)
  have hg : ∀ p ∈ bad, 0 < gap p := by
    rintro ⟨v,x,y⟩ ⟨⟨hv,hx,hy⟩,hn⟩
    change P v x y ≤ 0 at hn
    change x ∈ Icc (0 : ℝ) 1 at hx
    change y ∈ Icc (0 : ℝ) 1 at hy
    have h₁ := hx.2.lt_of_ne (by rintro rfl; exact (hr v hv y hy).not_ge hn)
    exact mul_pos (sub_pos.mpr h₁)
      (hy.1.lt_of_ne (by rintro rfl; exact (hl v hv x hx h₁).not_ge hn))
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ bad, δ ≤ gap p := by
    by_cases he : bad.Nonempty
    · obtain ⟨p, hp, hm⟩ := hb.exists_isMinOn he (show Continuous gap by
        unfold gap; fun_prop).continuousOn
      exact ⟨gap p, hg p hp, fun _ h ↦ hm h⟩
    exact ⟨1, zero_lt_one, fun p hp ↦ (he ⟨p, hp⟩).elim⟩
  obtain ⟨δ, hp, hm⟩ := hδ
  refine ⟨δ, hp, fun h hh hl v hv t ht ↦ ?_⟩
  by_contra! hx
  have hbad : (v, unit t, unit (h * t)) ∈ bad :=
    ⟨⟨hv, unit_mem ht, unit_mem (mul_nonneg hh.le ht)⟩, hx⟩
  exact hl.not_ge ((hm _ hbad).trans (spread ht hh.le))

end
end SPR.N9.Separated
