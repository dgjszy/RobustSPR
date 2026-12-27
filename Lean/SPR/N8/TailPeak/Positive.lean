import SPR.N8.TailPeak.Bend
import SPR.N8.TailPeak.Lower

/-!
# Every positive curvature contribution comes from one of three powers
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

theorem positiveIndex {U : ℝ} (hu : 0 < U) (hc : U ≤ P.curve) (hg : 5 / 2 ≤ P.G) :
    ∃ i : Fin 5, 0 < P.bend (4 - i.val) := by
  by_contra! h
  have he := Finset.sum_nonpos (s := Finset.univ)
    (fun i _ => mul_nonpos_of_nonneg_of_nonpos (P.even_nn i) (h i))
  exact (mul_pos P.spos' (hu.trans_le hc)).not_ge ((P.bends hg).trans he)

theorem e3 {U : ℝ} (hu : 0 < U) (hc : U ≤ P.curve) (hg : 5 / 2 ≤ P.G) : P.e < 3 := by
  obtain ⟨i,hi⟩ := P.positiveIndex hu hc hg
  linarith only [P.cap_pos hi (index i),Nat.cast_nonneg (α := ℝ) i.val]

theorem three (i : Fin 5) (hi : 0 < P.bend (4 - i.val)) :
    (4 - (i.val : ℝ)) = 2 ∨ (4 - (i.val : ℝ)) = 3 ∨ (4 - (i.val : ℝ)) = 4 := by
  have hh := P.cap_pos hi (index i)
  have he := P.ep
  fin_cases i <;> norm_num at hh ⊢ <;> linarith

end Point

end
end SPR.N8.TailPeak
