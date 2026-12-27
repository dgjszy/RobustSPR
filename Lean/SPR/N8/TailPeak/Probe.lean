import SPR.N8.TailPeak.Coordinates

/-!
# A second reading on the interval where the even width is subtracted
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

def earlier (Z : ℝ) := P.t-P.t/Z

theorem p₀p : 1 < P.p₀ := P.Ap.trans P.Ap₀

theorem range' {Z : ℝ} (hz : P.p₀ < Z) :
    P.h < P.earlier Z ∧ P.earlier Z < P.t := by
  have hp := zero_lt_one.trans (P.p₀p.trans hz)
  rw [p₀,div_lt_iff₀ (sub_pos.mpr P.ht)] at hz
  exact ⟨lt_sub_comm.mpr ((div_lt_iff₀ hp).mpr (by linarith only [hz])),
    sub_lt_self _ (div_pos P.pos hp)⟩

theorem shifted (Z : ℝ) (hz : P.p₀ < Z) {r : ℝ} (h : r ≠ P.t) :
    P.earlier Z - r = (P.t - r) * ((Z - P.t / (P.t - r)) / Z) := by
  have := zero_lt_one.trans (P.p₀p.trans hz)
  have := sub_ne_zero.mpr h.symm
  unfold earlier
  field_simp
  ring

theorem late (Z : ℝ) (hz : P.p₀ < Z) :
    P.l - P.earlier Z = (P.l - P.t) * ((Z + P.ℓ) / Z) := by
  have := zero_lt_one.trans (P.p₀p.trans hz)
  have := sub_pos.mpr P.tl
  unfold earlier ℓ
  field_simp
  ring

theorem center (Z : ℝ) (hz : P.p₀ < Z) :
    P.earlier Z = P.t * ((Z - 1) / Z) := by
  simpa [P.pos.ne'] using P.shifted Z hz P.pos.ne

end Point

end
end SPR.N8.TailPeak
