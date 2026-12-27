import SPR.N8.RateTables12.Verify

/-!
# Each cleared denominator is strictly positive on the incoming chart
-/

namespace SPR.N8.RateTables12

noncomputable section

open Gram Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


def vec (z y w t s T : ℝ) : ℕ → ℝ
  | 0 => z
  | 1 => y
  | 2 => w
  | 3 => t
  | 4 => s
  | 5 => T
  | _ => 0

private abbrev num (i : ℕ) : OfNat ℝ i := ⟨(i : ℝ)⟩

theorem actual (q : Bool) (z y w t s T : ℝ) :
    value (vec z y w t s T) (original q) = expression q z y w t s T := by
  have h (i : ℕ) [h : OfNat ℝ i] (e : (i : ℝ) = OfNat.ofNat i) : num i = h := by
    cases h
    exact congrArg OfNat.mk e
  have he : value (vec z y w t s T) (original q) =
      @expression ℝ _ _ _ (num 1) (num 2) (num 3) (num 4) q z y w t s T := by
    cases q <;> rfl
  rw [h 1 Nat.cast_one, h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num)] at he
  exact he

theorem undo {c : Change} {e : Expr} {x y : ℕ → ℝ} {i : ℕ} {a : ℝ}
    (hi : c.i = i) (hb : 0 < value x c.b) (he : value x c.a / value x c.b = a)
    (hy : Function.update x i a = y) (h : 0 ≤ value x (c.clear e)) :
    0 ≤ value y e := by
  rw [c.clear_spec hb, Change.pointAt, hi, he, hy] at h
  exact nonneg_of_mul_nonneg_left h (pow_pos hb _)

def liftUnit (t : ℝ) := t / (1 - t)

theorem lift_pos {t : ℝ} (ht : 0 ≤ t) (hl : t < 1) : 0 ≤ liftUnit t :=
  div_nonneg ht (sub_pos.mpr hl).le

theorem unit_undo {i : ℕ} {x y : ℕ → ℝ} {a : ℝ} {e : Expr} (ht : 0 ≤ a) (hl : a < 1)
    (hx : x i = liftUnit a) (hy : Function.update x i a = y)
    (h : 0 ≤ value x ((unit i).clear e)) : 0 ≤ value y e := by
  have hs : value x (unit i).b = 1 + x i := by change ((1:ℕ):ℝ) + x i=1 + x i;norm_num
  have ha : value x (unit i).a = x i := rfl
  refine undo rfl ?_ ?_ hy h
  · rw [hs, hx]
    exact add_pos_of_pos_of_nonneg one_pos (lift_pos ht hl)
  · rw [ha, hs, hx, div_eq_iff (add_pos_of_pos_of_nonneg one_pos (lift_pos ht hl)).ne']
    have hp := sub_pos.mpr hl
    unfold liftUnit
    field_simp
    ring

end
end SPR.N8.RateTables12
