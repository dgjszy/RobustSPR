import SPR.General.Loss.Endpoint

/-!
# Canonical supports at odd orders

Both active endpoints can be included without changing the box or the weak
reference. Inactive endpoints cannot occur, even in an arbitrary support.
-/

namespace SPR.General.Loss

open Polynomial

variable {n : ℕ} {K : Box n} {b : ℝ[X]}

namespace Alternating

/-- Physical endpoint selection agrees with the vanishing end coefficients. -/
def Canonical (A : Alternating K b) : Prop :=
  (A.nodes 0 = 0 ↔ b.coeff 0 = 0) ∧ (A.nodes (Fin.last n) = 1 ↔ b.coeff n = 0)

variable (A : Alternating K b)

include A in
theorem canonical (ho : Odd n) (h : Reference K b) :
    ∃ B : Alternating K b, B.Canonical := by
  have ha := K.contains_monicPoly K.lower (fun j ↦ ⟨le_rfl,K.ordered j⟩)
  have h₀ : ∃ B : Alternating K b, b.coeff 0 = 0 → B.nodes 0 = 0 := by
    by_cases hz : b.coeff 0 = 0
    · obtain ⟨B,hB⟩ := A.insert_zero ho (h.atZero ha hz) rfl
      exact ⟨B,fun _ ↦ hB⟩
    · exact ⟨A,fun he ↦ (hz he).elim⟩
  obtain ⟨B,hB⟩ := h₀
  by_cases hz : b.coeff n = 0
  · have hn := h.order
    obtain ⟨C,hc,hc'⟩ := B.insert_one ho (by omega) (h.atOne ha hz) rfl
    exact ⟨C,⟨fun he ↦ ((C.row 0).origin he).1,hc' ∘ hB⟩,
      ⟨fun _ ↦ hz,fun _ ↦ hc⟩⟩
  · exact ⟨B,⟨fun he ↦ ((B.row 0).origin he).1,hB⟩,
      ⟨fun he ↦ ((B.row _).infinity he).1,fun he ↦ (hz he).elim⟩⟩

theorem Canonical.interior {A : Alternating K b} (hc : A.Canonical)
    (i : Fin (n + 1)) :
    (0 < A.nodes i ∧ A.nodes i < 1) ↔
      (b.coeff 0 = 0 → 0 < i.val) ∧ (b.coeff n = 0 → i.val < n) := by
  constructor
  · rintro ⟨h₀,h₁⟩
    constructor
    · intro he
      exact A.ordered.lt_iff_lt.mp ((hc.1.mpr he).trans_lt h₀)
    · intro he
      exact A.ordered.lt_iff_lt.mp (h₁.trans_eq (hc.2.mpr he).symm)
  · rintro ⟨h₀,h₁⟩
    constructor
    · by_cases hi : i = 0
      · subst i
        exact lt_of_le_of_ne (A.row 0).axis.1
          (fun h ↦ (lt_irrefl 0) (h₀ (hc.1.mp h.symm)))
      · exact A.positive (Nat.pos_of_ne_zero (fun he ↦ hi (Fin.ext he)))
    · by_cases hi : i = Fin.last n
      · subst i
        exact lt_of_le_of_ne (A.row _).axis.2
          (fun h ↦ (lt_irrefl n) (h₁ (hc.2.mp h)))
      · exact A.below_one (lt_of_le_of_ne (Fin.le_last i) (fun he ↦ hi (Fin.ext he)))

end Alternating

/-- Exact global reduction at every odd order at least three. -/
theorem not_P_iff_canonical (hn : 3 ≤ n) (ho : Odd n) :
    ¬ P n ↔ ∃ K : Box n, (∀ j, K.lower j < K.upper j) ∧
      ∃ b : ℝ[X], Reference K b ∧ ∃ A : Alternating K b, A.Canonical := by
  rw [not_P_iff_alternating hn]
  constructor
  · rintro ⟨J,hw,b,hb,⟨A⟩⟩
    exact ⟨J,hw,b,hb,A.canonical ho hb⟩
  · rintro ⟨J,hw,b,hb,A,_⟩
    exact ⟨J,hw,b,hb,⟨A⟩⟩

end SPR.General.Loss

