import SPR.N8.TurnTables11.Formula

/-!
# Interpretation at a real four - coordinate point
-/

namespace SPR.N8.TurnTables11

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels

open RateTables12

private abbrev num (i : ℕ) : OfNat ℝ i := ⟨(i : ℝ)⟩

private theorem ofNum (i : ℕ) [h : OfNat ℝ i] (e : (i : ℝ) = OfNat.ofNat i) : num i = h := by
  cases h
  exact congrArg OfNat.mk e

theorem first_eval (a : Bool) (C U w m : ℝ) :
    value (vec C U w m 0 0) (first a) = short a C U w m := by
  have h : value (vec C U w m 0 0) (first a) =
      @short ℝ _ _ _ (num 1) (num 2) (num 4) (num 6) (num 9) (num 14) (num 126)
        a C U w m := by
    cases a <;> rfl
  rw [ofNum 1 Nat.cast_one, ofNum 2 (by norm_num), ofNum 4 (by norm_num),
    ofNum 6 (by norm_num), ofNum 9 (by norm_num), ofNum 14 (by norm_num),
    ofNum 126 (by norm_num)] at h
  exact h

theorem second_eval (a : Bool) (C U w m : ℝ) :
    value (vec C U w m 0 0) (second a) = long a C U w m := by
  have h : value (vec C U w m 0 0) (second a) =
      @long ℝ _ _ _ (num 1) (num 7) (num 8) (num 13) (num 16) (num 160)
        a C U w m := by
    cases a <;> rfl
  rw [ofNum 1 Nat.cast_one, ofNum 7 (by norm_num), ofNum 8 (by norm_num),
    ofNum 13 (by norm_num), ofNum 16 (by norm_num),
    ofNum 160 (by norm_num)] at h
  exact h

theorem update1 (b y z x u t : ℝ) :
    Function.update (vec b y z x u 0) 1 t = vec b t z x u 0 := by
  funext n
  rcases n with _|_|_|_|_|_|n <;> simp [vec]

end
end SPR.N8.TurnTables11
