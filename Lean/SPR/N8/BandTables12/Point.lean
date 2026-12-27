import SPR.N8.BandTables12.Formula

/-!
# Restoration of one interval for a concrete five - coordinate point
-/

namespace SPR.N8.BandTables12

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


open RateTables12

private abbrev num (i : ℕ) : OfNat ℝ i := ⟨(i : ℝ)⟩

private theorem ofNum (i : ℕ) [h : OfNat ℝ i] (e : (i : ℝ) = OfNat.ofNat i) : num i = h := by
  cases h
  exact congrArg OfNat.mk e

theorem first_eval (hi r : Bool) (b y z x u : ℝ) :
    value (vec b y z x u 0) (first hi r) = near hi r b y z x u := by
  have h : value (vec b y z x u 0) (first hi r) =
      @near ℝ _ _ _ (num 1) (num 2) hi r b y z x u := by
    cases hi <;> cases r <;> rfl
  rw [ofNum 1 Nat.cast_one, ofNum 2 (by norm_num)] at h
  exact h

theorem second_eval (l r : Bool) (y E z w : ℝ) :
    value (vec y E z w 0 0) (second l r) = far l r y E z w := by
  have h : value (vec y E z w 0 0) (second l r) =
      @far ℝ _ _ _ (num 1) (num 2) (num 3) (num 4) l r y E z w := by
    cases l <;> cases r <;> rfl
  rw [ofNum 1 Nat.cast_one, ofNum 2 (by norm_num), ofNum 3 (by norm_num),
    ofNum 4 (by norm_num)] at h
  exact h

theorem point_pos {b y z x u : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (i : ℕ) : 0 ≤ vec b y z x u 0 i := by
  rcases i with _|_|_|_|_|i
  · exact hb
  · exact hy
  · exact hz
  · exact hx
  · exact hu
  · cases i <;> exact le_rfl

theorem update0 (b y z x u t : ℝ) :
    Function.update (vec b y z x u 0) 0 t = vec t y z x u 0 := by
  funext n
  rcases n with _|_|_|_|_|_|n <;> simp [vec]

theorem update2 (b y z x u t : ℝ) :
    Function.update (vec b y z x u 0) 2 t = vec b y t x u 0 := by
  funext n
  rcases n with _|_|_|_|_|_|n <;> simp [vec]

theorem update3 (b y z x u t : ℝ) :
    Function.update (vec b y z x u 0) 3 t = vec b y z t u 0 := by
  funext n
  rcases n with _|_|_|_|_|_|n <;> simp [vec]

theorem update4 (b y z x u t : ℝ) :
    Function.update (vec b y z x u 0) 4 t = vec b y z x t 0 := by
  funext n
  rcases n with _|_|_|_|_|_|n <;> simp [vec]

end
end SPR.N8.BandTables12
