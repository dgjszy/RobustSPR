import SPR.N8.PathVariation
import SPR.N8.PathPoints
import SPR.N8.BandCatalogue

/-!
# The first complete contact-word sieve

Every ordered path on an actual witness satisfies the degree budget.
Applying this to the five band paths leaves 86 cut pairs, including
none in the double endpoint chart. The statement is necessary for
failure, with no sufficiency assertion for a surviving pair.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  {T : FiniteContactWitness K (numeratorPoly D.weak)} {B : ReferencePhase (numeratorPoly D.weak)}
  {k : PhaseChart} {p q : ℕ}

include hs hf

/-- The checker is sound for any proposed list, including extra or repeated
readings and both endpoint markers. -/
theorem PhaseChart.Realizes.no_excess (h : PhaseChart.Realizes T B k p q)
    (t : Test) (L : List Sample) : t.excess k p q L = false := by
  obtain ⟨R, hR, hsign⟩ :=
    ((eventually_tailPoint hs T).and (h.signed_points hs hf D t)).exists
  have hreal : Test.Interprets k p q t (t.poly K (numeratorPoly D.weak))
      (Sample.point hs T k R) := ⟨h.point_lt hs hf D hR, hsign⟩
  exact hreal.no_excess (t.degree h.toMatches (natDegree_numeratorPoly_le _)) L

/-- The exact pair of cuts of the given physical witness passes the sieve. -/
theorem PhaseChart.Realizes.survives (h : PhaseChart.Realizes T B k p q) :
    (p,q) ∈ k.survivors := by
  refine List.mem_filter.mpr ⟨h.candidate hs hf D, ?_⟩
  simp only [Bool.not_eq_true', overDegree, List.any_eq_false]
  intro t _
  rw [h.no_excess hs hf D t]
  decide

/-- The weak reference of any failed stable octic contact certificate
must have a nonzero constant or a nonzero eighth coefficient. -/
theorem weakReference_nonzero_end :
    (numeratorPoly D.weak).coeff 0 ≠ 0 ∨ (numeratorPoly D.weak).coeff 8 ≠ 0 := by
  obtain ⟨T⟩ := exists_finiteContactWitness hs hf D
  obtain ⟨B⟩ := exists_referencePhase hs hf D
  obtain ⟨k, p, q, h, _⟩ := PhaseChart.exists_realization hs hf D T B
  have hsurv := h.survives hs hf D
  by_contra! he
  have hleft := h.left
  have hright := h.right
  rw [if_pos he.1] at hleft
  rw [if_pos he.2] at hright
  have hk : k = .both := by
    cases k <;> simp [PhaseChart.offset, PhaseChart.dropTop] at *
  rw [hk, PhaseChart.both_empty] at hsurv
  contradiction

omit hs hf in
/-- A failure of the unrestricted octic proposition would produce one of
the remaining 86 physical words in a stable failed box. The reference and
all actual denominators, ordered contacts and original moments are retained. -/
theorem firstLoss_surviving_word (hfail : ¬ RobustSPRStatement) :
    ∃ (J : Box 8) (C : J.ContactCertificate)
      (W : FiniteContactWitness J (numeratorPoly C.weak))
      (A : ReferencePhase (numeratorPoly C.weak)) (c : PhaseChart) (i j : ℕ),
      J.Stable ∧ ¬ J.HasSPR ∧ PhaseChart.Realizes W A c i j ∧ (i,j) ∈ c.survivors := by
  obtain ⟨J, C, W, A, c, i, j, hs, hk, h, _⟩ := firstLoss_contactWord hfail
  exact ⟨J, C, W, A, c, i, j, hs, hk, h, h.survives hs hk C⟩

end
end SPR.N8
