import SPR.N8.TailPeak.Largest
import SPR.N8.TailPeak.Positive

/-!
# Budget inequality independent of the ordinary width distribution
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

variable {U g : ℝ}

/-- The peak provides a common bound on the available slope and curvature. -/
theorem budget (hu : 0 < U) (hc : U < P.curve) (_hg : 2 ≤ g) (hs : g < P.slope)
    (ht : 5 / 2 ≤ P.G) :
    P.e < 3 ∧ 0 < P.V 4 ∧ U * P.charge 4 < (P.G - g) * P.V 4 := by
  have he := P.e3 hu hc.le ht
  have hp : 0 < P.charge 4 := by unfold charge; linarith only [P.gp',he,P.ℓp]
  obtain ⟨i,hi⟩ := P.positiveIndex hu hc.le ht
  have hv : 0 < P.V 4 := pos_of_mul_pos_left
    ((mul_pos hi hp).trans_le (P.four (P.cap_pos hi (index i))
      (sub_le_self _ (Nat.cast_nonneg _)))) (P.cost_pos (index i)).le
  refine ⟨he,hv,?_⟩
  have hh : (∑ j, P.even j P.t*P.bend (4-j.val))*P.charge 4 ≤
      (∑ j, P.even j P.t*P.cost (4-j.val))*P.V 4 := by
    rw [Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => by
      linarith only [mul_le_mul_of_nonneg_left (P.allFour j hv he) (P.even_nn j)]
  apply lt_of_mul_lt_mul_left _ P.spos'.le
  linarith only [mul_le_mul_of_nonneg_right (P.bends ht) hp.le,hh,
    mul_le_mul_of_nonneg_right P.prices hv.le,
    mul_lt_mul_of_pos_right hc (mul_pos P.spos' hp),
    mul_lt_mul_of_pos_right hs (mul_pos P.spos' hv)]

end Point

end
end SPR.N8.TailPeak
