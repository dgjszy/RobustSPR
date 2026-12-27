import SPR.N9.FreeEndgame.Roof

/-!
# A single change of slope suffices on the cost side
-/

noncomputable section
namespace SPR.N9.FreeEndgame
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}
variable {l : Lines}

def bill (y : Prices) (l : Lines) (x : ℝ) :=
  val l.due + val l.charge * (val y.V + val y.theta * max 0 (x - val l.X0))

theorem rounded {i : ℕ} {y : Prices} :
    val (FreeCalc.left y l i) ≤ bill y l (val i) := by
  have hh := (Dyadic.sub i l.X0).le
  exact addL le_rfl (prod_lower le_rfl (addL le_rfl (prod_lower le_rfl hh)))

theorem piece {x : ℝ} {L U : ℕ} (hl : val L ≤ x) (hu : x ≤ val U)
    {y : Prices} {s k : ℝ} (h : bill y l x < roof s (val l.Y) k x) :
    bill y l (val L) < roof s (val l.Y) k (val L) ∨
    bill y l (val l.X0) < roof s (val l.Y) k (val l.X0) ∨
    bill y l (val U) < roof s (val l.Y) k (val U) := by
  suffices he : val l.due + val l.charge * val y.V =
      bill y l (val l.X0) by
    rcases le_total x (val l.X0) with hh|hh
    · rw [bill,max_eq_left (sub_nonpos.mpr hh),mul_zero,add_zero] at h
      rcases top hl hh h with ha|ha
      · left
        rwa [bill,max_eq_left (sub_nonpos.mpr (hl.trans hh)),mul_zero,add_zero]
      · exact Or.inr (Or.inl (he.symm.trans_lt ha))
    · right
      have eq : ∀ z, val l.X0 ≤ z →
          (bill y l z < roof s (val l.Y) k z ↔
            val l.due + val l.charge * (val y.V - val y.theta * val l.X0) <
              roof s (val l.Y) (k - val l.charge * val y.theta) z) := by
        intro z hz
        rw [bill,max_eq_right (sub_nonneg.mpr hz),roof,roof]
        constructor <;> intro hq <;> linarith only [hq]
      rw [eq _ le_rfl,eq _ (hh.trans hu)]
      exact top hh hu ((eq _ hh).mp h)
  simp only [bill,sub_self,max_self,mul_zero,add_zero]


end SPR.N9.FreeEndgame
end
