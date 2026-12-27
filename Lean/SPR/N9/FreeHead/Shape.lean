import SPR.N9.FreeHead.Root
import SPR.N9.FreeHead.Cap

/-!
# An algebraic upper bound on the first root product
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem shape_s :
    (C.s - C.c) * (C.i - C.z) < (C.ξ - C.z) * (C.i - C.c) := by
  have h := C.upper_fourth.trans (C.rising C.ui)
  unfold rootDiff at h
  linarith only [h,mul_pos (sub_pos.mpr C.zr) (sub_pos.mpr (C.su.trans C.ui))]

theorem shape_paid :
    (2 * C.earlyMass - 1) * (C.c - C.z) * (C.i - C.z) < (C.ξ - C.z) * (C.i - C.c) := by
  linarith only [C.shape_s,mul_lt_mul_of_pos_right C.mass_half (sub_pos.mpr C.zi)]

theorem angle_cost :
    C.earlyMass * ((C.π - C.z) / (C.b - C.z)) +
      (2 * C.earlyMass - 1) * ((C.π - C.c) / (C.c - C.b)) < 1 := by
  have ha : 2 * C.earlyMass - 1 < (C.s - C.c) / (C.c - C.z) := by
    rw [lt_div_iff₀ (sub_pos.mpr C.zc)]
    linarith only [C.mass_half]
  have hb := mul_lt_mul_of_pos_right ha (div_pos (sub_pos.mpr C.cπ) (sub_pos.mpr C.bc))
  exact (add_lt_add C.low_paid (hb.trans C.high_paid)).trans C.pole_cap

theorem root_disc (hm : 1 ≤ 2 * C.earlyMass) :
    C.π - C.c < C.c - C.z ∧
    4 * (2 * C.earlyMass - 1) * (C.π - C.c) * (C.c - C.z) <
      (1 - C.earlyMass) ^ 2 * (C.c - C.z - (C.π - C.c)) ^ 2 := by
  apply FreeHead.root_disc (sub_pos.mpr C.bc) (sub_lt_sub_left C.zb C.c)
    (sub_pos.mpr C.cπ) C.earlyMass_lt hm
  rw [show C.c - C.z + (C.π - C.c) = C.π - C.z by ring,sub_sub_sub_cancel_left]
  exact C.angle_cost

theorem mass_limit : 2 * (C.π - C.z) < 5 * (1 - C.earlyMass) * (C.i - C.z) := by
  by_cases hm : 3 ≤ 5 * C.earlyMass
  · obtain ⟨hc,hd⟩ := C.root_disc (by linarith only [hm])
    have hu := FreeHead.small_opening (sub_pos.mpr C.cπ) hc C.earlyMass_lt hm hd
    have hs := C.shape_paid.trans
      (mul_lt_mul_of_pos_right (sub_lt_sub_right C.ξπ C.z)
        (sub_pos.mpr (C.cπ.trans C.πi)))
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr C.zc).le
    linarith only [hs,mul_lt_mul_of_pos_right hu (sub_pos.mpr C.zi)]
  · linarith only [C.πi,mul_lt_mul_of_pos_right (lt_of_not_ge hm) (sub_pos.mpr C.zi)]


end SPR.N9.FreePin.Layout
end
