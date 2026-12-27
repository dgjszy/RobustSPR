import SPR.General.Prescribed.Tails
import SPR.General.Prescribed.Adaptive

/-!
# A dichotomy for adjacent moving positions

The pole interval for an interior adjacent pair is nonempty. It is
either the full positive ray or bounded away from both endpoints.
The latter case is equivalent to strict exclusion of the weak cone.
This leaves open whether that case can actually occur.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes Set

noncomputable section

variable {n : ℕ} {K : RawBox n} {D : ℝ[X]} {r : ℝ}

theorem smaller (hs : K.Stable) (hb : ¬ K.flip.Blocks (n + 1)) (hr : r ∈ domain K)
    {s : ℝ} (hp : 0 < s) (he : s ≤ r) : s ∈ domain K := by
  have hs' := RawBox.stable_flip hs
  have hv := larger hs' hb (reflect_domain hs hr) ((inv_le_inv₀ hr.1 hp).mpr he)
  simpa only [inv_inv, RawBox.flip_flip] using reflect_domain hs' hv

/-- Exact criteria for a finite upper bound and a strictly positive lower bound. -/
theorem endpoints (hs : K.Stable) (hne : (domain K).Nonempty) :
    (K.Blocks (n + 1) ↔ BddAbove (domain K)) ∧
    (K.flip.Blocks (n + 1) ↔ ∃ m : ℝ, 0 < m ∧ ∀ r ∈ domain K, m ≤ r) := by
  obtain ⟨x, hx⟩ := hne
  have hs' := RawBox.stable_flip hs
  refine ⟨⟨fun h ↦ ?_, ?_⟩, ⟨fun h ↦ ?_, ?_⟩⟩
  · obtain ⟨M, _, hM⟩ := bound hs h
    exact ⟨M, fun _ hr ↦ hM _ hr⟩
  · rintro ⟨M, hM⟩
    by_contra h
    exact (lt_add_one M).not_ge (hM (larger hs h hx ((hM hx).trans (lt_add_one M).le)))
  · obtain ⟨M, hp, hM⟩ := bound hs' h
    refine ⟨M⁻¹, inv_pos.mpr hp, fun r hr ↦ ?_⟩
    simpa only [inv_inv] using
      (inv_le_inv₀ hp (inv_pos.mpr hr.1)).mpr (hM _ (reflect_domain hs hr))
  · rintro ⟨m, hm, h⟩
    by_contra he
    exact (half_lt_self hm).not_ge (h _ (smaller hs he hx (half_pos hm)
      ((half_lt_self hm).le.trans (h _ hx))))

theorem full (hs : K.Stable) (hne : (domain K).Nonempty)
    (h : ¬ K.Blocks (n + 1)) (h' : ¬ K.flip.Blocks (n + 1)) :
    domain K = Ioi 0 := by
  obtain ⟨r, hr⟩ := hne
  refine Set.Subset.antisymm (fun _ hx ↦ hx.1) ?_
  intro s h₀
  rcases le_total r s with he | he
  · exact larger hs h hr he
  · exact smaller hs h' hr h₀ he

/-- On any strictly excluded box with an Euler direction the upper
relaxation is already blocked. -/
theorem block_direction (hs : K.Stable) (ht : K.NegativeTests)
    (h : Adjacent.Direction K D) : K.Blocks (n + 1) := by
  intro q hn hd hp
  by_contra! hh
  apply mul_ne_zero X_ne_zero hn
  apply h.excludes hs ht
  refine ⟨?_, by simp, ?_, fun a ha w hw ↦ ?_⟩
  · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  · rw [coeff_X_mul]
    exact hp _
  · rw [Pole.pair_shift]
    exact mul_nonneg hw.le (hh _ ha _)

theorem flip_pair {j : ℕ}
    (hk : ∀ i, (i : Fin (n + 1)).val ≠ j → i.val ≠ j + 1 → K.lower i = K.upper i) :
    ∀ i : Fin (n + 1), i.val ≠ n - (j + 1) → i.val ≠ n - (j + 1) + 1 →
      K.flip.lower i = K.flip.upper i := by
  intro i hi hi'
  apply hk
  · rw [Fin.val_rev]
    omega
  · rw [Fin.val_rev]
    omega

/-- Full ray or two finite positive ends. Here the original weak tests
are unrestricted real polynomials, with no coefficient signs assumed. -/
theorem pair_range (hs : K.Stable) {j : ℕ} (hl : 1 ≤ j) (hu : j + 1 < n)
    (hk : ∀ i, (i : Fin (n + 1)).val ≠ j → i.val ≠ j + 1 → K.lower i = K.upper i) :
    (domain K).Nonempty ∧
      (¬ K.NegativeTests → domain K = Ioi 0) ∧
      (K.NegativeTests → ∃ l u : ℝ, 0 < l ∧ domain K ⊆ Icc l u) := by
  have hne := adjacent hs hl hu hk
  have hs' := RawBox.stable_flip hs
  refine ⟨hne, fun h ↦ full hs hne (fun hb ↦ h (negative hs hb)) ?_, fun h ↦ ?_⟩
  · intro hb
    have ht := negative_flip hs' (negative hs' hb) (by omega)
    exact h (by simpa using ht)
  · obtain ⟨_, hD⟩ := Adjacent.direction_of_pair hs hl hu hk
    obtain ⟨_, hD'⟩ := Adjacent.direction_of_pair hs' (by omega : 1 ≤ n - (j + 1))
      (by omega) (flip_pair hk)
    obtain ⟨h₁, h₂⟩ := endpoints hs hne
    obtain ⟨u, hu⟩ := h₁.mp (block_direction hs h hD)
    obtain ⟨l, hl, hh⟩ := h₂.mp (block_direction hs' (negative_flip hs h (by omega)) hD')
    exact ⟨l, u, hl, fun _ h ↦ ⟨hh _ h, hu h⟩⟩

end

end SPR.General.Prescribed
