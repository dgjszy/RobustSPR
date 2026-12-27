import SPR.General.Regular.Count
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ordered physical contacts and their heights

The monic auxiliary polynomial is used for interpolation only. The
sources retain their actual leading coefficients. Every chain starts
and ends at finite, strictly positive frequencies.
-/

namespace SPR.General.Regular

open Polynomial WideBoxes

variable {n k : ℕ} {K : RawBox n} {b h : ℝ[X]}

/-- An ordered full set of actual positive-frequency contacts. -/
structure Chain (K : RawBox n) (b : ℝ[X]) where
  source : Fin (n + 1) → ℝ[X]
  freq : Fin (n + 1) → ℝ
  height : Fin (n + 1) → ℝ
  ordered : StrictMono freq
  contact : ∀ i, Contact K b (source i) (freq i) (height i)
  sign : ∀ i, 0 < (-1 : ℝ) ^ (n - i.val) * height i

namespace Tests

def reindex (T : Tests K k) (e : Equiv.Perm (Fin k)) : Tests K k where
  source := T.source ∘ e
  freq := T.freq ∘ e
  weight := T.weight ∘ e
  mem i := T.mem (e i)
  pos i := T.pos (e i)
  nonneg i := T.nonneg (e i)
  used := by
    obtain ⟨i, hi⟩ := T.used
    exact ⟨e.symm i, by simpa using hi⟩
  col := by
    intro j
    simpa only [Function.comp_apply] using
      ((Equiv.sum_comp e fun i ↦ T.weight i * moment (T.source i) (T.freq i) j).trans_le (T.col j))

theorem ordered_sign (T : Tests K (n + 1)) (H : Full K b h) (hord : StrictMono T.freq)
    (i : Fin (n + 1)) : 0 < T.weight i ∧ ∃ l, Contact K b (T.source i) (T.freq i) l ∧
      0 < (-1 : ℝ) ^ (n - i.val) * l := by
  obtain ⟨hw, l, R, hl⟩ := T.orientation H i
  have hs : StrictMono (fun i ↦ T.freq i ^ 2) :=
    fun i j hij ↦ pow_lt_pow_left₀ (hord hij) (T.pos i).le (by decide)
  have hp := signed_nodeDenominator_pos hs i
  rw [Nat.add_sub_cancel] at hp
  refine ⟨hw, l, R, ?_⟩
  apply pos_of_mul_pos_left _ (sq_nonneg (nodeDenominator (fun j ↦ T.freq j ^ 2) i))
  convert mul_pos hp hl using 1
  ring

end Tests

theorem Full.chain (H : Full K b h) : Nonempty (Chain K b) := by
  obtain ⟨k, hk, ⟨T⟩⟩ := H.toWeak.tests
  have he := le_antisymm hk (T.length H)
  subst k
  let e := Tuple.sort T.freq
  let U := T.reindex e
  have ho : StrictMono U.freq :=
    (Tuple.monotone_sort _).strictMono_of_injective ((T.distinct H).comp e.injective)
  choose l hrow hsign using fun i ↦ (U.ordered_sign H ho i).2
  exact ⟨U.source, U.freq, l, ho, hrow, hsign⟩

/-- A normalized reference retains the same orientations and actual box.
Keep its exact positive scale available for transport of an existing chain. -/
theorem Full.normalize (H : Full K b h) :
    ∃ r : ℝ, 0 < r ∧ (C r * b).Monic ∧ Full K (C r * b) h := by
  have hl := H.toWeak.lead.1
  have hp := inv_pos.mpr hl
  let c := C b.leadingCoeff⁻¹ * b
  have hm : c.Monic := by
    unfold c Monic
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hl.ne']
  have hd : c.natDegree = n := (natDegree_C_mul hp.ne').trans H.exact_degree
  have hw : Weak K c := by
    refine ⟨H.order, H.stable, H.failed, hm.ne_zero, hd.le, fun a ha w ↦ ?_⟩
    have he : Segment.pairing a c w = b.leadingCoeff⁻¹ * Segment.pairing a b w := by
      simp [c, Segment.pairing, Segment.value, mul_assoc]
    rw [he]
    exact mul_nonneg hp.le (H.pair a ha w)
  exact ⟨_, hp, hm, hw, hd, hw.hurwitz (by
    simp only [c, coeff_C_mul]
    exact mul_pos hp (H.positive (Nat.zero_le _))), H.high⟩

/-- A real critical subbox, preserving the full support and every frozen
coefficient, has this representation if the next monic order succeeds. -/
theorem chain_of_failure (hn : 3 ≤ n) (hs : K.Stable) (hf : ¬ K.Solved)
    (hp : P (n + 1)) :
    ∃ t : unitInterval, 0 < t ∧ ∃ b h : ℝ[X], b.Monic ∧ Full (K.cut t) b h ∧
      Nonempty (Chain (K.cut t) b) := by
  obtain ⟨t, ht, hc, _⟩ := RawBox.cut_threshold hs hf
  have hj := RawBox.cut_stable hs t
  obtain ⟨b, hb, hd, hw⟩ := hc.weak
  have H : Weak (K.cut t) b := ⟨hn, hj, hc.1, hb, hd, hw⟩
  obtain ⟨h, h₁, h₂⟩ := RawBox.strict_high hj hp hc.1
  have hs' := RawBox.stable_flip hj
  have hf' := mt (RawBox.solved_iff_flip hj).mpr hc.1
  obtain ⟨l, l₁, l₂⟩ := RawBox.strict_high hs' hp hf'
  have ha := Full.of_both H (higher_of_ratio hj h₁ h₂) (higher_of_ratio hs' l₁ l₂)
  obtain ⟨r, _, hm, hc⟩ := ha.normalize
  exact ⟨t, ht, C r * b, h, hm, hc, hc.chain⟩

end SPR.General.Regular
