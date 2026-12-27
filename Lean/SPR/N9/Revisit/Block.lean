import SPR.N9.Revisit.Open

/-!
# No homogeneous slope passes all three original tests
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

abbrev cutPoint : ℝ := max C.z C.ρ

/-- The additional tests at the early pin and both late pins have been discharged. -/
theorem blocked {g : ℝ} (hg : 0 < g) : ¬ C.acceptable C.cutPoint g 0 := by
  intro h₀
  obtain ⟨e,hp,h⟩ := C.open_intercept h₀
  unfold cutPoint at h
  rcases lt_trichotomy C.z C.ρ with hz|hz|hz
  · rw [max_eq_right hz.le] at h
    obtain ⟨t,zt,tr,ht⟩ := C.before_max h hz
    have he := tr.trans C.ρη
    have hl := C.early_pair he hg hp C.zpos.le zt C.second_z C.old_z
    have hm := C.mid_pair (C.zpos.trans zt) hg hp tr C.ρη C.second_ρ C.signρ
    exact (C.open_pair C.αz hz (C.ρc.trans C.ca) (min_le_right _ _) hl hm).elim
      (C.free_obstruction (C.zpos.trans zt) he hg hp ht)
  · rw [max_eq_left hz.ge] at h
    exact (C.open_same hz hg hp).elim (C.free_obstruction C.zpos C.zη hg hp h)
  rw [max_eq_left hz.le] at h
  obtain ⟨t,rt,tz,ht⟩ := C.before_max h hz
  have hr := C.origin.trans (C.ωα.trans C.αρ)
  have he := tz.trans C.zη
  have hl := C.early_pair he hg hp hr.le rt C.second_ρ C.signρ
  have hm := C.mid_pair (hr.trans rt) hg hp tz C.zη C.second_z C.old_z
  exact (C.open_pair C.αρ hz (C.zr.trans C.ra) ((min_le_right _ _).trans hz.le) hl hm).elim
    (C.free_obstruction (hr.trans rt) he hg hp ht)

end Layout

end
end SPR.N9.Relocate
