import SPR.N8.Tail56.Shares

/-!
# Reassembling values and derivatives from the four powers
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Price

open Five Middle

def sum (D : Data) (b : Bool) (t c d : ℝ) :=
  ∑ i, coeff D.E i * reading b D.h D.l t c d i

theorem summed (D : Data) (b : Bool) (t c d : ℝ) :
    sum D b t c d = (t * D.E.derivative.eval t * (c * (t - D.h) * (D.l - t))+
      D.E.eval t * (-(↑(Tail56.pow b) : ℝ) * c * (t - D.h) * (D.l - t)-
        d * (t - D.h) * (D.l - t) + c * t * (D.l + D.h - 2 * t))) / (t * t ^ Tail56.pow b) := by
  obtain ⟨h₁,h₂⟩ := values D.ew.degree t
  rw [← h₁,← h₂,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold reading
  ring

theorem read (D : Data) (b : Bool) {t : ℝ} (ht : D.h < t)
    (hl : t < D.l) (c d : ℝ) :
    c * (test D b t * (1 / (t - D.h) + 1 / (t - D.l) + Middle.slope D.E t-↑(Tail56.pow b) / t))-
      d * test D b t / t = D.δ * sum D b t c d := by
  have hp := D.hpos.trans ht
  have hw := D.ew.pos _ hp
  have := sub_pos.mpr ht
  have := sub_pos.mpr hl
  rw [summed D b,← neg_sub D.l t,div_neg]
  unfold test Middle.slope
  rw [denom]
  field_simp
  ring

end Price

end
end SPR.N8.Tail56
