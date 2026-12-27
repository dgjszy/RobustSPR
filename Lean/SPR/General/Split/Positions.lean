import SPR.General.Split.Alternative
import SPR.General.Split.Boxes

/-!
# A transversal criterion for two axes

Each admissible price defines a set of powers with negative width cost.
A set of powers works precisely when it meets every such set on each
axis. In particular every superset works on the very same data.
-/

namespace SPR.General.Split

open WideBoxes

noncomputable section

variable {h r m n p : ℕ}

/-- Meet the negative width set of every nontrivial nonnegative price
whose lower-end costs are nonnegative. -/
def Hits (G : Grid ℝ h r) (p : ℕ) (S : Set (Fin m)) : Prop :=
  ∀ D : Dual ℝ h m, (∀ a, 0 ≤ D.α a) → (∀ j, 0 ≤ D.β j) →
    ((∃ a, 0 < D.α a) ∨ (∃ j, 0 < D.β j)) → (∀ j, 0 ≤ base G p D j) →
    ∃ j ∈ S, extra G p D j < 0

theorem possible_iff_hits {g : Grid ℝ h r} {T : Set (Fin m)} (ht : ∀ i, 0 < g.t i) :
    Possible g p T ↔ Hits g p T := by
  rw [possible_iff ht]
  constructor
  · intro hn D ha hb hp hc
    by_contra! he
    exact hn ⟨D, ha, hb, hp, hc, he⟩
  · rintro hh ⟨D, ha, hb, hp, hc, he⟩
    obtain ⟨j, hj, hx⟩ := hh D ha hb hp hc
    exact hx.not_ge (he j hj)

/-- Every physical coefficient belongs to exactly one of the two lists. -/
def powers (n : ℕ) : (Fin (length n 0) ⊕ Fin (length n 1)) ≃ Fin (n + 1) :=
  Equiv.ofBijective (Sum.elim (power n 0) (power n 1)) (by
    constructor
    · rintro (i | i) (j | j) he <;>
        simp only [Sum.elim_inl, Sum.elim_inr, power, Fin.mk.injEq] at he <;>
        first | omega | congr 1; ext; omega
    · intro k
      rcases Nat.mod_two_eq_zero_or_one k.val with he | he
      · refine ⟨.inl ⟨k.val / 2, by unfold length; omega⟩, ?_⟩
        exact Fin.ext (show 2 * (k.val / 2) + 0 = k.val by omega)
      · refine ⟨.inr ⟨k.val / 2, by unfold length; omega⟩, ?_⟩
        exact Fin.ext (show 2 * (k.val / 2) + 1 = k.val by omega))

/-- Interleave two arbitrary parity lists. -/
def join (n : ℕ) (u : Fin (length n 0) → ℝ) (v : Fin (length n 1) → ℝ)
    (i : Fin (n + 1)) : ℝ := Sum.elim u v ((powers n).symm i)

@[simp] theorem join_even {u : Fin (length n 0) → ℝ} {v : Fin (length n 1) → ℝ}
    (i : Fin (length n 0)) : join n u v (power n 0 i) = u i := by
  change Sum.elim u v ((powers n).symm (powers n (.inl i))) = _
  rw [Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] theorem join_odd {u : Fin (length n 0) → ℝ} {v : Fin (length n 1) → ℝ}
    (i : Fin (length n 1)) : join n u v (power n 1 i) = v i := by
  change Sum.elim u v ((powers n).symm (powers n (.inr i))) = _
  rw [Equiv.symm_apply_apply, Sum.elim_inr]

theorem each_power {P : Fin (n + 1) → Prop} (he : ∀ j, P (power n 0 j))
    (ho : ∀ j, P (power n 1 j)) (i) : P i := by
  obtain ⟨j | j, rfl⟩ := (powers n).surjective i
  · exact he j
  · exact ho j

variable {G : Grid ℝ (n - 2) r} {S T : Finset (Fin (n + 1))}

/-- All and only the prescribed positions move. -/
def Realized (G : Grid ℝ (n - 2) r) (S : Finset (Fin (n + 1))) : Prop :=
  ∃ K : RawBox n, StrictBoth G K ∧ ∀ i, K.lower i < K.upper i ↔ i ∈ S

/-- Constraints on the two lists of powers with common physical data. -/
def Meets (G : Grid ℝ (n - 2) r) (S : Finset (Fin (n + 1))) : Prop :=
  Hits G 0 {j | power n 0 j ∈ S} ∧ Hits G 1 {j | power n 1 j ∈ S}

private theorem interleave
    (he : Possible G 0 {j | power n 0 j ∈ S}) (ho : Possible G 1 {j | power n 1 j ∈ S}) :
    Realized G S := by
  obtain ⟨X, hx, hs⟩ := he
  obtain ⟨Y, hy, hu⟩ := ho
  let l := join n X.lo Y.lo
  let w := join n X.w Y.w
  have hl (i) : 0 < l i :=
    each_power (P := fun k ↦ 0 < l k) (fun j ↦ by simpa [l] using hx.1 j)
      (fun j ↦ by simpa [l] using hy.1 j) i
  have hw (i) : 0 ≤ w i :=
    each_power (P := fun k ↦ 0 ≤ w k) (fun j ↦ by simpa [w] using hx.2.1 j)
      (fun j ↦ by simpa [w] using hy.2.1 j) i
  have hm (i) : 0 < w i ↔ i ∈ S :=
    each_power (P := fun k ↦ 0 < w k ↔ k ∈ S) (fun j ↦ by simpa [w] using hs j)
      (fun j ↦ by simpa [w] using hu j) i
  let K : RawBox n :=
    ⟨l, fun i ↦ l i + 2 * w i, hl, fun i ↦ le_add_of_nonneg_right (by have := hw i; positivity)⟩
  have he : part n 0 K.lower K.upper = X := by
    simp [part, K, l, w, show ∀ x : ℝ, 2 * x / 2 = x by intro x; ring]
  have ho : part n 1 K.lower K.upper = Y := by
    simp [part, K, l, w, show ∀ x : ℝ, 2 * x / 2 = x by intro x; ring]
  refine ⟨K, ⟨he.symm ▸ hx, ho.symm ▸ hy⟩, ?_⟩
  intro i
  change l i < l i + 2 * w i ↔ _
  rw [lt_add_iff_pos_right, ← hm i]
  exact mul_pos_iff_of_pos_left (by norm_num)

private theorem realized_axis {K : RawBox n} (hf : StrictFits G p (part n p K.lower K.upper))
    (hs : ∀ i, K.lower i < K.upper i ↔ i ∈ S) :
    Possible G p {j | power n p j ∈ S} := by
  refine ⟨_, hf, fun j ↦ ?_⟩
  simp only [part, Set.mem_setOf_eq, ← hs]
  constructor <;> intro h <;> linarith

/-- This is a complete criterion at fixed data. The two choices of
coefficients are independent, while the weights and nodes are identical. -/
theorem realized_iff (ht : ∀ i, 0 < G.t i) : Realized G S ↔ Meets G S := by
  unfold Meets
  rw [← possible_iff_hits ht, ← possible_iff_hits ht]
  constructor
  · rintro ⟨_, ⟨he, ho⟩, hs⟩
    exact ⟨realized_axis he hs, realized_axis ho hs⟩
  · exact fun h ↦ interleave h.1 h.2

theorem Meets.mono (h : Meets G S) (hst : S ⊆ T) : Meets G T := by
  constructor
  · intro D ha hb hp hc
    obtain ⟨j, hj, he⟩ := h.1 D ha hb hp hc
    exact ⟨j, hst hj, he⟩
  · intro D ha hb hp hc
    obtain ⟨j, hj, he⟩ := h.2 D ha hb hp hc
    exact ⟨j, hst hj, he⟩

/-- With a least set, every superset and only a superset is possible. -/
theorem Least.iff_subset (hl : Least G S) : Realized G T ↔ S ⊆ T := by
  constructor
  · rintro ⟨K, hk, ht⟩ j hj
    exact (ht j).mp (hl.2.2 K hk.both j hj)
  · intro hs
    have hr := realized_iff (S := S) hl.1.2.2.1
    exact (realized_iff hl.1.2.2.1).mpr ((hr.mp hl.2.1).mono hs)

end

end SPR.General.Split
