import SPR.N9.EarlyFour.Window

/-!
# Fifth contact and terminal pair with the same Hermite budget

The amplitude bound is used before eliminating the first mass.
Both actual one-ended families are covered in either orientation.
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

variable {D : Frame} (F : D.Fifth)

def allowance := 1 - D.surplusFour F.v

theorem rooms (h : D.Live) :
    D.mass * D.doubleWindow < F.allowance ∧ F.allowance < 1 :=
  ⟨lt_sub_iff_add_lt.mpr (h.double_charge F.cv F.vd),
    sub_lt_self _ (h.positive_surplus F.cv)⟩

theorem improved (h : D.Live) (b : F.Budget) :
    D.doubleWindow * (F.clip + F.reduced / unit (D := D)) < F.allowance := by
  have hm : F.clip + F.reduced / unit (D := D) < D.mass := by
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ unit_pos]
    have he := F.main h b
    rw [show D.initial * (D.h - D.τ) = D.mass * unit (D := D) by unfold unit initial; ring] at he
    have hh : F.clip * unit (D := D) < F.plain := F.plain_low b
    linarith only [he,hh]
  rw [mul_comm]
  exact (mul_lt_mul_of_pos_right hm D.double_pos).trans (F.rooms h).1

theorem terminal {q : ℝ} (h : D.Live)
    (ht : F.clip / D.mass + D.window * D.latePenalty * F.carry q < 1) :
    D.doubleWindow * F.clip < F.allowance * (1 - D.doubleWindow * F.carry q) := by
  have he : F.clip / D.mass < 1 - D.doubleWindow * F.carry q := lt_sub_iff_add_lt.mpr ht
  have hp := (div_pos F.clip_pos D.mass_pos).trans he
  rw [div_lt_iff₀ D.mass_pos] at he
  refine (mul_lt_mul_of_pos_left he D.double_pos).trans ?_
  rw [mul_left_comm, mul_comm D.doubleWindow D.mass]
  exact mul_lt_mul_of_pos_left (F.rooms h).1 hp |>.trans_eq (mul_comm _ _)

end
end SPR.N9.Twelve.Frame.Fifth

namespace SPR.N9.Ratio115
noncomputable section
open Twelve SPR.N8

theorem Short.four {D : Frame} {F : D.Fifth} (H : Short F) :
    D.doubleWindow * (F.clip + F.reduced / Frame.Fifth.unit (D := D)) < F.allowance ∧
      F.allowance < 1 ∧ D.window < D.doubleWindow :=
  ⟨F.improved H.account.first.actual H.account.actual,
    (F.rooms H.account.first.actual).2,D.enlarged⟩

theorem Tail.four {D : Frame} {F : D.Fifth} {p q : ℝ} (H : Tail F p q) :
    D.doubleWindow * F.clip < F.allowance * (1 - D.doubleWindow * F.carry q) :=
  F.terminal H.initial.account.first.actual H.first

end
end SPR.N9.Ratio115
