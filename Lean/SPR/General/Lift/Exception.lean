import SPR.General.Lift.Eventual
import SPR.General.Lift.Test

/-!
# The only possible failures below the eventual threshold

If the exact count never fails at an even order, both relaxed problems
admit strict solutions on any given stable failed box with that count.
Their real-point determinant is then positive for every pair at every
positive real point. Conversely this incompatibility suffices for failure.
-/

namespace SPR.General

open Polynomial WideBoxes

variable {n k : ℕ} {S : Finset (Fin (n + 1))}

theorem HighFailure.even_count (h : HighFailure S) : EvenCount S.card := by
  have hm := h.persist (by omega : n ≤ n + n)
  exact ⟨n + n, ⟨n, rfl⟩, _, Finset.card_map _, hm.raw⟩

namespace WideBoxes.RawBox

variable {K : RawBox n}

/-- Strict solutions of the two separate one-degree relaxations exist,
but no pair has a nonpositive symmetric determinant at a positive point. -/
structure Incompatible (K : RawBox n) : Prop where
  high : ∃ h : ℝ[X], Positive n h ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a h w
  low : ∃ p : ℝ[X], Positive n p ∧ ∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 →
    0 < ratioRe (X * a) p w
  apart : ∀ h p : ℝ[X], Positive n h → Positive n p →
    (∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a h w) →
    (∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 → 0 < ratioRe (X * a) p w) →
    ∀ x : ℝ, 0 < x → 0 < p.eval x * h.eval (-x) + p.eval (-x) * h.eval x

theorem Incompatible.failed (hi : K.Incompatible) (hs : K.Stable) : ¬ K.Solved := by
  intro hk
  obtain ⟨h, p, hh, hp, hw, pw, he, hn⟩ := compatible_of_solved hs zero_lt_one hk
  have hd := hi.apart h p hh hp hw pw 1 zero_lt_one
  rw [he, one_mul] at hd
  rw [one_mul] at hn
  linarith only [hd, mul_neg_of_neg_of_pos hn (hh.real_pos _ zero_lt_one)]

theorem Incompatible.odd (hi : K.Incompatible) (hs : K.Stable) : Odd n := by
  rcases Nat.even_or_odd n with h | h
  · exact (hi.failed hs ((solved_iff_separate hs h).mpr ⟨hi.high, hi.low⟩)).elim
  · exact h

/-- It suffices that neither reading of this particular support can
block one more high degree. This does not quantify over other supports. -/
theorem no_high (hs : K.Stable)
    (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S)
    (he : ¬ (HighFailure S ∨ HighFailure (S.map Fin.revPerm.toEmbedding))) :
    ¬ K.Solved ↔ Odd n ∧ K.Incompatible := by
  constructor
  · intro hf
    have hsf : RawFailsAt S := ⟨_, hs, ht, hf⟩
    have hn := (show 1 ≤ 3 by decide).trans hsf.necessary.1
    obtain ⟨J, hj, hi, hu⟩ := sparse_outer hs
    have hc : ¬ J.Blocks (n + 1) := by
      intro h
      have ht' : HighFailure S := ⟨J, hj, fun i ↦ (hu i).trans (ht i), h⟩
      exact he (Or.inl ht')
    have hd : ¬ J.flip.Blocks (n + 1) := by
      intro h
      have ht' : HighFailure (S.map Fin.revPerm.toEmbedding) := by
        refine ⟨J.flip, stable_flip hj, fun i ↦ ?_, h⟩
        change J.lower i.rev < J.upper i.rev ↔ _
        rw [hu, ht, Finset.mem_map]
        exact ⟨fun hi ↦ ⟨i.rev, hi, Fin.rev_rev _⟩, by
          rintro ⟨j, hj, rfl⟩
          simpa using hj⟩
      exact he (Or.inr ht')
    have hhigh := strict_high_inside hn hs hf hi hc
    have hlow := low_of_flip (K := K) (strict_high_inside hn (stable_flip hs)
      (fun h ↦ hf ((solved_iff_flip hs).mpr h)) hi.flip hd)
    have hh : K.Incompatible := by
      refine ⟨hhigh, hlow, fun h p hh hp hw pw x hx ↦ lt_of_not_ge ?_⟩
      intro hle
      obtain ⟨r, hr, hz⟩ := symmetric_zero hp hh hx hle
      exact hf (solved_of_root hs hp hh pw hw hr hz)
    exact ⟨hh.odd hs, hh⟩
  · exact fun h ↦ h.2.failed hs

/-- If this count fails nowhere in even degree, a missing direction
would give a contradiction by extending one orientation indefinitely. -/
theorem below_eventual (hs : K.Stable)
    (ht : ∀ i, K.lower i < K.upper i ↔ i ∈ S) (he : ¬ EvenCount S.card) :
    ¬ K.Solved ↔ Odd n ∧ K.Incompatible := by
  apply no_high hs ht
  rintro (h | h)
  · exact he h.even_count
  · exact he (by simpa using h.even_count)

end WideBoxes.RawBox

end SPR.General
