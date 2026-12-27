import SPR.N9.PeakPlace.Distance

/-!
# All width terms share the same positive normalizer
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

namespace Place
variable (P : Place)

def R (i : Fin 5) := P.even i P.t/P.S P.t
def O (i : Fin 4) := P.odd i P.t/P.S P.t

theorem Xp : 0 < P.X P.t :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr P.rt) (sub_pos.mpr P.st))
    (sub_pos.mpr P.ht)) (sub_pos.mpr P.tl)

theorem Tp : 0 < P.T P.t :=
  mul_pos (mul_pos (mul_pos (mul_pos P.tp (sub_pos.mpr P.ct)) (sub_pos.mpr P.dt))
    (sub_pos.mpr P.jt)) (sub_pos.mpr P.tz)

theorem Rp (i : Fin 5) : 0 ≤ P.R i :=
  div_nonneg (mul_nonneg (P.ep i) (mul_pos P.Xp (pow_pos P.tp _)).le) P.sp.le

theorem Op (i : Fin 4) : 0 ≤ P.O i :=
  div_nonneg (mul_nonneg (P.dp i) (mul_pos P.Tp (pow_pos P.tp _)).le) P.sp.le

theorem total : ∑ i, P.R i < 1-∑ i, P.O i := by
  rw [lt_sub_iff_add_lt]
  simp only [R,O,← Finset.sum_div,← add_div,div_lt_one P.sp]
  have := P.kp
  unfold Box.K at this
  linarith

end Place
end
end SPR.N9.PeakPlace
