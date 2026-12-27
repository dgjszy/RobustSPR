import SPR.N9.FreeOptics.Fraction

/-!
# Keeping the same product and gap after moving the physical corners
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

open FreeOptics

def evenProduct := (C.ρ - C.α) * (C.π - C.α)

theorem iγ : C.i < C.γ := C.iv.trans C.vγ
theorem igN : C.i < C.n := C.iγ.trans C.γn
theorem nq : C.n < C.q := C.np.trans C.pq
theorem iδ : C.i < C.δ := C.igN.trans (C.nN.trans C.Nδ)
theorem iq : C.i < C.q := C.igN.trans C.nq

theorem evenProduct_pos : 0 < C.evenProduct :=
  mul_pos (sub_pos.mpr C.αρ) (sub_pos.mpr (C.αz.trans (C.zξ.trans C.ξπ)))

theorem product_prefix :
    C.evenProduct * (C.γ - C.α + (C.δ - C.i)) ≤ C.evenGap * (C.γ - C.i) * (C.δ - C.i) := by
  have h := C.evenAxis.initial_product
  rw [C.even_gap_eq,Width115.Axis.prod] at h
  change (C.evenAxis.ρ - C.zero - (C.evenAxis.α - C.zero))*
    (C.evenAxis.π - C.zero - (C.evenAxis.α - C.zero))*
    (C.evenAxis.γ - C.zero - (C.evenAxis.α - C.zero) + (C.evenAxis.δ - C.zero - (C.evenAxis.i - C.zero))) ≤
    C.evenGap * (C.evenAxis.γ - C.zero - (C.evenAxis.i - C.zero)) * (C.evenAxis.δ - C.zero - (C.evenAxis.i - C.zero))
  simp only [sub_sub_sub_cancel_right]
  exact h

theorem room_prefix :
    C.evenGap * ((C.γ - C.α) * (C.γ - C.i)) ≤ C.evenRoom * (C.δ - C.Y) * (C.γ - C.α + (C.δ - C.i)) := by
  have h := C.evenAxis.initial_room
  rw [C.even_gap_eq,C.even_room_eq] at h
  change C.evenGap * ((C.evenAxis.γ - C.zero - (C.evenAxis.α - C.zero))*
      (C.evenAxis.γ - C.zero - (C.evenAxis.i - C.zero))) ≤
    C.evenRoom * (C.evenAxis.δ - C.zero - (C.evenAxis.k - C.zero))*
      (C.evenAxis.γ - C.zero - (C.evenAxis.α - C.zero) + (C.evenAxis.δ - C.zero - (C.evenAxis.i - C.zero)))
  simp only [sub_sub_sub_cancel_right]
  exact h

theorem even_product_bound :
    C.evenProduct < C.evenGap * ((C.n - C.i) * (C.q - C.i) / (C.q - C.z + (C.n - C.i))) := by
  have hh : C.evenProduct ≤ C.evenGap * pair (C.i - C.α) (C.γ - C.i) (C.δ - C.i) := by
    rw [pair,show C.i - C.α + (C.γ - C.i) = C.γ - C.α by ring,← mul_div_assoc,
      le_div_iff₀ (add_pos (sub_pos.mpr (C.αz.trans C.zv |>.trans C.vγ)) (sub_pos.mpr C.iδ))]
    rw [← mul_assoc]
    exact C.product_prefix
  have hz := sub_pos.mpr C.zi
  have ht := sub_pos.mpr C.iγ
  have hd := sub_pos.mpr C.iδ
  have h₁ := div_lt_div_of_pos_left (mul_pos ht hd) (add_pos (add_pos hz ht) hd)
    (add_lt_add_left (add_lt_add_left (sub_lt_sub_left C.αz C.i) (C.γ - C.i)) (C.δ - C.i))
  have h₂ := raise_both hz ht hd (sub_lt_sub_right C.γn C.i) (sub_lt_sub_right C.δq C.i)
  refine hh.trans_lt (mul_lt_mul_of_pos_left (h₁.trans ?_) C.evenGap_pos)
  simpa only [pair,show C.q - C.z + (C.n - C.i) = C.i - C.z + (C.n - C.i) + (C.q - C.i) by ring] using h₂


end SPR.N9.FreePin.Layout
end
