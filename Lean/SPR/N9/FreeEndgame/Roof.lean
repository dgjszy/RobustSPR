import SPR.N9.FreeBounds.Second
import SPR.N9.FreeCalc.Lines

/-!
# Upper lines with and without scaling by S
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

/-- Affine majorant of the resources available at the sixth contact. -/
def roof (s y k x : ℝ) := (1 - x * s) * y + x * k

theorem scaled_roof (v : State) (f : FreeCalc.Range) (p : Gaps) (l : Lines) (x : ℕ) :
    roof (val p.s) (val l.YS) (val v.S * val (l.H - f.t)) (val x) ≤
      val (scaled v f p l x) := by
  rw [roof,← mul_assoc]
  exact addU (prod_upper (diff_upper unit.ge (prod_lower le_rfl le_rfl)) le_rfl (nn _))
    (prod_upper (prod_upper le_rfl le_rfl (nn _)) le_rfl (nn _))

theorem line_roof (f : FreeCalc.Range) (p : Gaps) (l : Lines) (x : ℕ) :
    roof (val p.s) (val l.Y) (val (l.H - f.t)) (val x) ≤ val (line f p l x) :=
  addU (prod_upper (diff_upper unit.ge (prod_lower le_rfl le_rfl)) le_rfl (nn _))
    (prod_upper le_rfl le_rfl (nn _))

theorem roof_order {x y s S k K Y : ℝ} (hx : 0 ≤ x) (hs : s ≤ S) (ht : 0 ≤ 1 - x * S)
    (hy : y ≤ Y) (hp : 0 ≤ Y) (hk : k ≤ K) : roof S y k x ≤ roof s Y K x := by
  have hh := sub_le_sub (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left hs hx)
  exact add_le_add ((mul_le_mul_of_nonneg_left hy ht).trans (mul_le_mul_of_nonneg_right hh hp))
    (mul_le_mul_of_nonneg_left hk hx)

theorem top {x : ℝ} {L U : ℕ} (hl : val L ≤ x) (hu : x ≤ val U)
    {w s y k : ℝ} (h : w < roof s y k x) :
    w < roof s y k (val L) ∨ w < roof s y k (val U) := by
  have he : ∀ j, roof s y k j = y + (k - s * y) * j := by intro j; unfold roof; ring
  simp only [he] at h ⊢
  rcases le_total 0 (k - s * y) with ha|ha
  · exact Or.inr (h.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hu ha) _))
  exact Or.inl (h.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hl ha) _))


end SPR.N9.FreeEndgame
end
