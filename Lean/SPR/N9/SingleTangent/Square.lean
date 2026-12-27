import SPR.N9.SingleTangent.Rate

/-!
# A common tangent and a two - sided quadratic constraint
-/
noncomputable section
namespace SPR.N9.SingleTangent
open SingleScale SPR.N8
variable (C : Pole44.Chart) {hs : C.row = 6} {L : Twin.Pair}

theorem square (hu : C.Upper hs L) (hv : (C.capture hs L).Live) :
    C.earlyRatio * (C.initialSlope L)^2*
      ((C.s - C.τ) * (C.h - C.τ) * (C.δ - C.τ) * (C.w - C.τ)) < 4 * (C.b - C.τ)^2 := by
  have hh := C.paid hu hv
  have he := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (sub_lt_sub_right (C.δp.trans C.pl) C.τ)
    (mul_pos (sub_pos.mpr C.τs) (sub_pos.mpr C.τh'))) (sub_pos.mpr C.τw)
  have ht := mul_le_mul_of_nonneg_left he.le (sq_nonneg (C.earlyRatio * C.initialSlope L))
  apply (mul_lt_mul_iff_right₀ C.earlyPos).mp
  unfold Pole44.Chart.penalty at hh
  linarith only [ht,hh]

theorem radius (hu : C.Upper hs L) (hv : (C.capture hs L).Live) :
    let t := readout C
    t.q * ((C.a - C.τ) * C.initialSlope L)^2 * t.s <
      4 * (t.a * t.X * t.b)^2 * (1 - t.H) * (1 - t.Z) := by
  let t := readout C
  have ha := sub_pos.mpr C.τa
  have hw := sub_pos.mpr C.τw
  have hx := sub_pos.mpr (C.τs.trans (C.sd.trans C.dx))
  have hh := sub_pos.mpr C.τh'
  have hd := sub_pos.mpr (C.τw.trans (C.wN.trans C.Nδ))
  have he : 1 - t.H = t.x / t.h := by
    have hp := t.hp
    rw [Layout.H]
    field_simp
    ring
  dsimp only
  rw [he,Layout.z_minus,q_eq]
  change C.earlyRatio * ((C.a - C.τ) * C.initialSlope L)^2 * rel C C.s <
    4 * (rel C C.a * (1 / rel C C.x) * rel C C.b)^2 * (rel C C.x / rel C C.h) * (rel C C.x / rel C C.δ)
  unfold rel
  field_simp
  linarith only [square C hu hv]

theorem tangent (hs : C.row = 6) :
    let t := readout C
    ∃ e z : ℝ, t.Tangent e ∧
      1 / t.q < 2 + 2 * t.a / t.b - t.a / t.s + t.a * t.X + e - z ∧
      t.q * z^2 * t.s < 4 * (t.a * t.X * t.b)^2 * (1 - t.H) * (1 - t.Z) := by
  obtain ⟨L,h,g⟩ := C.real_live hs
  exact ⟨fee C,(C.a - C.τ) * C.initialSlope L,three C,
    lower_charge C (hs := hs) (L := L) g,radius C g h⟩

end SPR.N9.SingleTangent
end
