import SPR.General.FixedFactor.Moments
import SPR.General.FiniteContactMoment

/-!
# Degree cost of a prescribed stable factor

Failure after multiplication is equivalent to a long alternating
subsequence of the original contact coordinates, including both ends.
The roots and the sign of the leading coefficient of the factor are free.
-/

namespace SPR.General.FixedFactor

open Polynomial WideBoxes Regular Essential

noncomputable section

variable {n m : ℕ} {K : RawBox n} {b g : ℝ[X]}

/-- An alternating subsequence of length n+q+1 among the original contacts. -/
def Alternating (K : RawBox n) (b : ℝ[X]) (q : ℕ) : Prop :=
  ∃ (R : Fin (n + q + 1) → Node K b) (c : ℝ), StrictMono (fun i ↦ (R i).x) ∧
    ∀ i, 0 < c * ((-1 : ℝ) ^ (n + q - i.val) * (R i).l)

private theorem constant_moment (hn : 1 ≤ m) {u μ : Fin (m + 1) → ℝ}
    (hμ : ∀ p : ℝ[X], p.natDegree ≤ m - 1 → ∑ i, μ i * p.eval (u i) = 0)
    (i j : Fin (m + 1)) :
    μ i * nodeDenominator u i = μ j * nodeDenominator u j := by
  cases m with
  | zero => omega
  | succ k => exact zero_moment_mul_nodeDenominator (k := k) hμ i j

private theorem annihilate (hn : 1 ≤ m) {u : Fin (m + 1) → ℝ}
    (hu : Function.Injective u) {p : ℝ[X]} (hp : p.natDegree ≤ m - 1) :
    ∑ i, p.eval (u i) / nodeDenominator u i = 0 := by
  cases m with
  | zero => omega
  | succ k => exact sum_eval_div_nodeDenominator (k := k) hu hp

/-- The phase at the largest coordinate fixes all the signs. -/
theorem failure_iff (H : Weak K b) (hg : IsHurwitz g) :
    ¬Solved K g ↔ Alternating K b g.natDegree := by
  have hn := H.order
  constructor
  · intro hf
    obtain ⟨R, w, hs, hp, hm⟩ := ordered H hg hf
    let u (i) := (R i).x
    let μ (i) := w i * (R i).l
    have hμ (P : ℝ[X]) (hd : P.natDegree ≤ n + g.natDegree - 1) :
        ∑ i, μ i * P.eval (u i) = 0 := by
      simpa only [μ, u, mul_assoc] using hm P hd
    refine ⟨R, μ 0 * nodeDenominator u 0, hs, fun i ↦ ?_⟩
    rw [← constant_moment (by omega) hμ i 0]
    have hd : 0 < (-1 : ℝ) ^ (n + g.natDegree - i.val) * nodeDenominator u i :=
      signed_nodeDenominator_pos hs i
    calc
      _ < _ := mul_pos (mul_pos (hp i) (sq_pos_of_ne_zero (R i).ne)) hd
      _ = _ := by unfold μ; ring
  · rintro ⟨R, c, hs, ht⟩ h
    obtain ⟨P, hd, hp⟩ := (criterion H hg).mp h
    let u (i) := (R i).x
    have hpos (i) : 0 < c * (P.eval (u i) / nodeDenominator u i) := by
      have hi : 0 < (-1 : ℝ) ^ (n + g.natDegree - i.val) * nodeDenominator u i :=
        signed_nodeDenominator_pos hs i
      have he : 0 < (R i).l ^ 2 := sq_pos_of_ne_zero (R i).ne
      apply pos_of_mul_pos_left _ he.le
      calc
        _ < _ := div_pos (mul_pos (ht i) (hp (R i))) hi
        _ = _ := by
          have hnz := nodeDenominator_ne_zero (v := u) hs.injective i
          change _ / _ = c * (P.eval (R i).x / nodeDenominator u i) * (R i).l ^ 2
          field_simp
    have he := Finset.sum_pos (s := Finset.univ) (fun i _ ↦ hpos i) Finset.univ_nonempty
    rw [← Finset.mul_sum, annihilate (u := u) (by omega) hs.injective hd, mul_zero] at he
    exact lt_irrefl _ he

/-- Once one prescribed factor works, every stable factor of at least
that degree works on this critical box. -/
theorem monotone (H : Weak K b) {h : ℝ[X]} (hg : IsHurwitz g) (hh : IsHurwitz h)
    (hle : g.natDegree ≤ h.natDegree) (hs : Solved K g) : Solved K h := by
  obtain ⟨P, hd, hp⟩ := (criterion H hg).mp hs
  exact (criterion H hh).mpr ⟨P, by omega, hp⟩

end

end SPR.General.FixedFactor
