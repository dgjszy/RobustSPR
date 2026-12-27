import SPR.N8.PathPoints
import SPR.N8.Alternation

/-!
# Saturated paths using only strict boxes

The five lists below use zero, true endpoints and selected physical contacts.
The ninth contact is never used. The last anchor is always the fourth lower
even root. The first negative reading can be a true band boundary or the first
contact itself. The paths are verified from the actual two cuts.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

namespace FullPaths

open Sample PhaseChart

/-- Cut pairs with a saturated upper-odd T path starting at the first upper even root. -/
def upper : List (ℕ × ℕ) := [(1,6),(0,6),(1,7),(0,7),(1,5),(7,7)]

/-- Cut pairs with a saturated lower-odd T path starting at the first lower odd root. -/
def lower : List (ℕ × ℕ) := [(0,2),(0,1)]

/-- Cut pairs with a saturated lower-odd T path starting at the first contact. -/
def initial : List (ℕ × ℕ) := [(3,6),(4,6),(4,8)]

/-- The remaining saturated L word is 012334566. -/
def long : List (ℕ × ℕ) := [(2,6)]

/-- Conditions for a path of degree d. All contacts are zero based. -/
def Checks (p q : ℕ) (t : Test) (d : ℕ) (a : Fin (d + 1) → Sample) : Prop :=
  t.budget .positive = d ∧ a 0 = .zero ∧ a (Fin.last d) = .root 6 false ∧
  (∀ i, (a i).valid .positive = true ∧
    t.read .positive p q (a i) = some (i.val % 2 == 1)) ∧
  ∀ i : Fin d, Sample.before .positive p q (a i.castSucc) (a i.succ) = true

instance (p q : ℕ) (t : Test) (d : ℕ) (a : Fin (d + 1) → Sample) :
    Decidable (Checks p q t d a) := by unfold Checks; infer_instance

/-- The upper T path reads a common 2233 pattern and the eighth contact. -/
def upperPath (i : ℕ) : Fin 13 → Sample :=
  ![zero, root 0 true, touch i, root 1 true, touch (i+1), touch (i+2), root 2 false,
    touch (i+3), root 4 false, root 4 true, touch 7, root 5 true, root 6 false]

/-- The two words with a lower odd first anchor. -/
def lowerPath : Fin 13 → Sample :=
  ![zero, root 1 false, touch 0, root 2 true, root 2 false, touch 3, root 3 false,
    touch 4, touch 5, root 4 true, touch 6, root 6 true, root 6 false]

/-- Three words share an initial contact and two possible orderings of the late anchors. -/
def initialPath (short : Bool) : Fin 13 → Sample :=
  if short then
    ![zero, touch 0, touch 1, root 0 true, touch 2, root 2 true, root 2 false,
      touch 5, root 3 false, touch 6, touch 7, root 4 true, root 6 false]
  else
    ![zero, touch 0, touch 1, root 0 true, touch 2, root 2 true, root 2 false,
      touch 5, root 3 false, root 4 true, touch 6, root 6 true, root 6 false]

/-- The last true even root supplies the fifteenth open gap for the L path. -/
def longPath : Fin 16 → Sample :=
  ![zero, touch 0, touch 1, root 0 true, root 1 true, touch 2, touch 3, root 2 false,
    touch 4, touch 5, root 3 false, root 4 true, touch 6, touch 7, root 5 true, root 6 false]

theorem upper_checks : upper.all (fun c ↦ decide (Checks c.1 c.2 (.even true) 12
    (upperPath (if c.1 = 7 then 3 else 1)))) = true := by decide +kernel

theorem lower_checks : lower.all (fun c ↦ decide (Checks c.1 c.2 (.even false) 12
    lowerPath)) = true := by decide +kernel

theorem initial_checks : initial.all (fun c ↦ decide (Checks c.1 c.2 (.even false) 12
    (initialPath (c.2 == 8)))) = true := by decide +kernel

theorem long_checks : long.all (fun c ↦ decide (Checks c.1 c.2 .both 15 longPath)) =
    true := by decide +kernel

end FullPaths

noncomputable section

variable {K : Box 8} (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  {T : FiniteContactWitness K (numeratorPoly D.weak)} {B : ReferencePhase (numeratorPoly D.weak)}
  {p q : ℕ}

include hs hf

/-- A checked path on a realized word produces strict full alternation of the
actual polynomial on a finite interval. The bound uses the same physical box. -/
theorem PhaseChart.Realizes.saturates (h : PhaseChart.Realizes T B .positive p q)
    {t : Test} {d : ℕ} {a : Fin (d + 1) → Sample} (hc : FullPaths.Checks p q t d a) :
    ∃ R, Saturates (t.poly K (numeratorPoly D.weak)) d (bandPoint hs 6 false)
      (fun i ↦ (a i).point hs T .positive R) := by
  obtain ⟨R, hR, hsign⟩ :=
    ((eventually_tailPoint hs T).and (h.signed_points hs hf D t)).exists
  obtain ⟨hd, hz, hl, he, ho⟩ := hc
  refine ⟨R, (t.degree h.toMatches (natDegree_numeratorPoly_le _)).trans_eq hd,
    Fin.strictMono_iff_lt_succ.mpr ?_, ?_, ?_, ?_⟩
  · intro i
    exact h.point_lt hs hf D hR _ _ (he _).1 (he _).1 (ho i)
  · rw [hz]
    exact le_rfl
  · rw [hl]
    exact le_rfl
  · intro i
    have hr := hsign (a i) (by rw [Test.readable, (he i).1, (he i).2]; rfl)
    rw [Test.bit, (he i).2] at hr
    exact hr

end
end SPR.N8
