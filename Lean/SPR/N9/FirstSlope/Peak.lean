import SPR.N9.SecantCap.Physical

/-!
# First low quotient at the third true odd root

The peak abscissa x is below z/k. Monotonicity permits the replacement
in A, while the second slope is still charged at the actual peak.
-/

noncomputable section
namespace SPR.N9.FirstSlope
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)
open Secant Chord9

def bill := (k M - r M) / k M * ((k M - s M) / (k M - c M))

theorem zk : z M < k M := (zI M).trans (H M).ik

theorem first : (low M).A (z M / k M) = bill M := by
  have hz := RiseData.zp M
  have hk := RiseData.kp M
  have hc := sub_pos.mpr (((RiseData.cs M).trans (sz M)).trans (zk M))
  change Secant.pair (r M / z M) (s M / z M) (c M / z M) (z M / k M) = _
  rw [Secant.pair,bill]
  have eq (t : ℝ) : 1 - t / z M * (z M / k M) = (k M - t) / k M := by field_simp
  rw [eq,eq,eq]
  field_simp

variable {M} (p : Peak M)

theorem upper :
    bill M < 1 - PeakChord.g p * p.x := by
  have hv := ThirdFloor.before_pos p
  change k M / z M * p.x < 1 at hv
  rw [div_mul_eq_mul_div,div_lt_one (RiseData.zp M),mul_comm] at hv
  rw [← first, PeakChord.g,rate_eq p.xp]
  exact Low.anti (low M) p.xp ((lt_div_iff₀ (RiseData.kp M)).mpr hv)
    ((div_le_one (RiseData.kp M)).mpr (zk M).le)

theorem right : PeakChord.j p < P M / z M :=
  rate_small p.xp (low M).RH
    (Low.prod p.xp (p.gap.le.trans (small M _).le) (low M).hi)
    (Low.prod p.xp (p.gap.le.trans (small M _).le) (low M).pi)

theorem left : 0 < PeakChord.g p :=
  (pair_good p.xp (low M).rp (low M).rc (low M).cs
    (Low.prod p.xp (p.gap.le.trans (small M _).le) (low M).si)).pos

theorem loss (M : Face) : (1 - inverseMax M) * h M < P M * (1 - bill M) := by
  obtain ⟨p⟩ := Secant.exists_peak M
  have hz := RiseData.zp M
  have hh := hz.trans ((zl M).trans (lh M))
  have hd := domain M (Descent.fifthRow M)
  change h M / z M * y M < 1 at hd
  rw [div_mul_eq_mul_div,div_lt_one hz] at hd
  have ht := (lt_div_iff₀ hz).mp (right p)
  have hs : PeakChord.j p * y M * h M < P M := by
    linarith only [ht,mul_lt_mul_of_pos_left hd (PeakChord.jp p)]
  linarith only [mul_lt_mul_of_pos_right (PeakChord.raw p) hh,
    mul_lt_mul_of_pos_left hs (mul_pos (left p) p.xp),
    mul_lt_mul_of_pos_left (upper p) (P_pos M)]

end SPR.N9.FirstSlope
end
