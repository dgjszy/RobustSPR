import SPR.N9.Relocate.Coincide

/-!
# Moving the earlier factor, without sorting the first weak and true roots
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

/-- A necessary distance inequality for the two physical single-end layouts. -/
theorem obstruction_at_max : ¬ C.fits (max C.z C.ρ) := by
  intro h
  rcases lt_trichotomy C.z C.ρ with hz|hz|hz
  · rw [max_eq_right hz.le] at h
    obtain ⟨t,zt,tr,ht⟩ := C.earlier_fit h hz
    have hp := C.zpos.trans zt
    have he := tr.trans C.ρη
    let D := C.cut he ht
    have hl := C.below D hp he C.zpos.le zt C.second_z C.old_z
    have hm := C.between D hp he tr C.ρη C.second_ρ C.signρ
    exact (C.from_pair C.αz hz (C.ρc.trans C.ca) (min_le_right _ _) hl hm).elim
      (C.obstruction D hp he)
  · rw [max_eq_left hz.ge] at h
    let D := C.cut C.zη h
    exact (C.coincident hz D).elim (C.obstruction D C.zpos C.zη)
  rw [max_eq_left hz.le] at h
  obtain ⟨t,rt,tz,ht⟩ := C.earlier_fit h hz
  have hr := C.origin.trans (C.ωα.trans C.αρ)
  have hp := hr.trans rt
  have he := tz.trans C.zη
  let D := C.cut he ht
  have hl := C.below D hp he hr.le rt C.second_ρ C.signρ
  have hm := C.between D hp he tz C.zη C.second_z C.old_z
  exact (C.from_pair C.αρ hz (C.zr.trans C.ra) ((min_le_right _ _).trans hz.le) hl hm).elim
    (C.obstruction D hp he)

/-- After cancellation the distance obstruction is linear in the larger node. -/
theorem distance :
    C.v*C.y*(C.η+C.O-max C.z C.ρ) ≤ C.η*C.O*(C.v+C.y-max C.z C.ρ) := by
  have h := le_of_not_gt C.obstruction_at_max
  have hp := C.zpos.trans_le (le_max_left C.z C.ρ)
  apply le_of_mul_le_mul_left _ hp
  linarith only [h]

end Layout

end
end SPR.N9.Relocate
