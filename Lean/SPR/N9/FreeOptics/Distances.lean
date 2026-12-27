import SPR.N9.FreeOptics.Room

/-!
# Simultaneous bounds for the true early even roots
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem head_offset : C.z - C.α < C.a - C.z := by
  have h := C.front.gain.trans (sub_lt_self _ (one_div_pos.mpr (sub_pos.mpr C.ωz)))
  exact (one_div_lt_one_div (sub_pos.mpr C.za) (sub_pos.mpr C.αz)).mp h

theorem split_gap :
    C.i - C.z - C.evenGap = C.π - C.z + (C.ρ - C.α) := by
  unfold evenGap
  ring

theorem early_even :
    C.ξ - C.z < C.π - C.z ∧
    C.i - C.z - C.evenGap < 3 * (C.π - C.z) ∧
    2 * (C.ρ - C.z) < C.i - C.z - C.evenGap ∧
    3 * (C.ρ - C.α) < 2 * (C.i - C.z - C.evenGap) ∧
    C.i - C.z - C.evenGap < 2 * (C.π - C.α) := by
  rw [C.split_gap]
  have hr := C.ρη.trans C.ηπ
  constructor
  · exact sub_lt_sub_right C.ξπ C.z
  constructor
  · linarith only [C.head_offset,C.aρ,hr]
  constructor
  · linarith only [C.αz,hr]
  constructor
  · linarith only [C.head_offset,C.aρ,hr]
  · linarith only [C.αz,hr]

def gainProduct := (C.n - C.i) * (C.q - C.i) / (C.q - C.z + (C.n - C.i))
def earlyDen := max (C.ξ - C.z) ((C.i - C.z - C.evenGap) / 2)

theorem earlyDen_pos : 0 < C.earlyDen := lt_max_of_lt_left (sub_pos.mpr C.zξ)

theorem first_reach :
    C.ρ - C.α < C.evenGap * C.gainProduct / C.earlyDen := by
  have ha := sub_pos.mpr C.αρ
  have hd : C.earlyDen < C.π - C.α := by
    refine max_lt (by linarith only [C.ξπ,C.αz]) ?_
    linarith only [C.early_even.2.2.2.2]
  exact (lt_div_iff₀ C.earlyDen_pos).mpr
    ((mul_lt_mul_of_pos_left hd ha).trans C.even_product_bound)

theorem norm_gap_lt :
    C.normPt C.k + C.evenGap / C.lateUnit < C.chord.C := by
  change C.normPt C.k + C.evenGap / C.lateUnit < C.normPt C.γ
  unfold normPt
  rw [← add_div]
  apply div_lt_div_of_pos_right _ C.lateUnit_pos
  have h := C.evenRoom_pos
  unfold evenRoom at h
  linarith only [h,C.kY]


end SPR.N9.FreePin.Layout
end
