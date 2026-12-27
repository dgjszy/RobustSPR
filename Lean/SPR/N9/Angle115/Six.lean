import SPR.N9.Angle115.Five

/-!
# The sixth term restores the true first-root displacement
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

open Budget115 Chord12

def charge (o : ℝ) := D.quote o 0 + D.fees

theorem earliest {o : ℝ} (hp : 0 ≤ o) (ho : o < D.r) :
    Bill D.a D.b (Chord12.first o) (D.quote o 0) := by
  rcases hp.eq_or_lt with h|h
  · subst o
    have ha := D.athe
    have hb := D.athe.trans D.ab'
    refine ⟨D.ab',?_,?_,?_⟩ <;>
      simp [quote,Budget115.price,Chord12.first,ha.ne',hb.ne']
  exact Bill.past D.ab' h (ho.trans D.ra)

theorem quote_pos {o : ℝ} (hp : 0 ≤ o) (ho : o < D.r) : 0 < D.charge o :=
  add_pos_of_nonneg_of_pos (D.earliest hp ho).amount D.fees_pos

namespace Live
variable {D} (h : D.Live)
include h

theorem sixth {o : ℝ} (hp : 0 ≤ o) (ho : o < D.r) :
    D.zeroShare o + D.poleShare o + D.charge o * D.shortFrom o D.b ≤ 1 := by
  have he := ((D.earliest hp ho).mul h.payment).compare
  change (1+(D.b-D.a)*D.charge o)*(D.b/(D.b-o)*D.short D.b) ≤ D.a/(D.a-o)*D.short D.a at he
  rw [← D.short_rescale (D.athe.trans D.ab'),← D.short_rescale D.athe] at he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr D.ab')
  linarith only [he,D.cap_eq (ho.trans D.ra)]
end Live

end
end SPR.N9.Twelve.Frame
