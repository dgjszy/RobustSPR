import SPR.General.Split.Cone

/-!
# Complete one-axis alternative

After minimizing the weighted price at each test, a unit lower end tests
the base coefficient. A unit half width with zero lower end tests the
extra coefficient. Conversely, strict feasibility for a relaxed design
survives adding small positive lower ends and all requested widths.
-/

namespace SPR.General.Split

open Set Filter
open scoped Topology

noncomputable section

variable {h r m : ℕ} {G : Grid ℝ h r} {p : ℕ} {S : Set (Fin m)}
  {X : Axis ℝ m} {y : Fin r → ℝ}

/-- The exact support is prescribed. Each lower end must be positive. -/
def Possible (G : Grid ℝ h r) (p : ℕ) (S : Set (Fin m)) : Prop :=
  ∃ X : Axis ℝ m, StrictFits G p X ∧ ∀ j, 0 < X.w j ↔ j ∈ S

private theorem positive_seed (ht : ∀ i, 0 < G.t i) (S : Set (Fin m)) :
    ∃ X y, Allowed G S X y ∧ (∀ j, 0 < X.lo j) ∧ ∀ j ∈ S, 0 < X.w j := by
  classical
  let Y : Axis ℝ m := ⟨fun _ ↦ 1, fun j ↦ if j ∈ S then 1 else 0⟩
  have hw (j) : 0 ≤ Y.w j := by simp [Y]; split <;> norm_num
  refine ⟨Y, fun i ↦ Y.value (G.t i),
    ⟨fun _ ↦ zero_le_one, hw, fun j hj ↦ by simp [Y, hj], ?_⟩,
    fun _ ↦ one_pos, fun j hj ↦ by simp [Y, hj]⟩
  intro i
  rw [sub_self, abs_zero]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw _) (pow_nonneg (ht i).le _)

private theorem perturb {ι : Type} [Finite ι] {v : ι → ℝ} (hv : ∀ i, v i < 0) (u : ι → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, (1 : ℝ) * v i + t * u i < 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 1 * v i + t * u i < 0 := by
    refine eventually_all.mpr fun i ↦ ?_
    have hc : Continuous (fun t : ℝ ↦ 1 * v i + t * u i) := by fun_prop
    exact (hc.continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds (show 1 * v i + 0 * u i < 0 by simpa using hv i)))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hp.and he).exists

private theorem possible_of_output (ht : ∀ i, 0 < G.t i)
    (ho : ∃ v ∈ outputs G p S, ∀ i, v i < 0) : Possible G p S := by
  obtain ⟨_, ⟨X, y, hx, rfl⟩, hv⟩ := ho
  obtain ⟨Y, z, hy, hl, hw⟩ := positive_seed ht S
  obtain ⟨t, htt, hb⟩ := perturb hv (out G p Y z)
  have hm := hx.blend G hy (a := 1) zero_le_one htt.le
  have hn (i) : out G p (blend 1 t X Y) ((1 : ℝ) • y + t • z) i < 0 := by
    rw [blend_out]
    exact hb i
  refine ⟨blend 1 t X Y, ⟨?_, hm.2.1, fun a ↦ neg_neg_iff_pos.mp (hn (.inl a)),
    _, hm.2.2.2, fun j ↦ hn (.inr j)⟩, ?_⟩
  · intro j
    exact add_pos_of_nonneg_of_pos (mul_nonneg zero_le_one (hx.1 j)) (mul_pos htt (hl j))
  · intro j
    constructor
    · exact fun h ↦ by_contra fun h' ↦ h.ne' (hm.2.2.1 j h')
    · intro hj
      exact add_pos_of_nonneg_of_pos (mul_nonneg zero_le_one (hx.2.1 j)) (mul_pos htt (hw j hj))

/-- Select the cheaper of the two extremal values independently at each node. -/
def cheapest (G : Grid ℝ h r) (p : ℕ) (D : Dual ℝ h m) (X : Axis ℝ m) (i : Fin r) : ℝ :=
  X.value (G.t i) + if price G p D i < 0 then X.radius (G.t i) else -X.radius (G.t i)

private theorem cheapest_bands (ht : ∀ i, 0 < G.t i) (hw : ∀ j, 0 ≤ X.w j)
    (D : Dual ℝ h m) : InBands G X (cheapest G p D X) := by
  intro i
  have hr : 0 ≤ X.radius (G.t i) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw _) (pow_nonneg (ht i).le _)
  rw [cheapest, add_sub_cancel_left]
  split <;> simp [abs_of_nonneg hr]

theorem cheapest_cost (D : Dual ℝ h m) :
    cost G p X D (cheapest G p D X) = minimum G p X D := by
  rw [cost_eq, minimum_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold cheapest
  split
  · rename_i hi
    rw [abs_of_neg hi]
    ring
  · rename_i hi
    rw [abs_of_nonneg (le_of_not_gt hi)]
    ring

private theorem minimum_nonneg (ht : ∀ i, 0 < G.t i) (D : Dual ℝ h m)
    (hn : ∀ X y, Allowed G S X y → 0 ≤ cost G p X D y)
    (hl : ∀ j, 0 ≤ X.lo j) (hw : ∀ j, 0 ≤ X.w j) (hs : ∀ j ∉ S, X.w j = 0) :
    0 ≤ minimum G p X D := by
  rw [← cheapest_cost]
  exact hn _ _ ⟨hl, hw, hs, cheapest_bands ht hw D⟩

private theorem of_prices (ht : ∀ i, 0 < G.t i)
    (d : Fin h ⊕ Fin m → ℝ) (hd : ∀ i, 0 ≤ d i) (hne : ∃ i, 0 < d i)
    (hh : ∀ v ∈ outputs G p S, 0 ≤ ∑ i, d i * v i) :
    ∃ D, Blocks G p D S := by
  let D : Dual ℝ h m := ⟨fun a ↦ d (.inl a), fun j ↦ d (.inr j)⟩
  have hn (X y) (hx : Allowed G S X y) : 0 ≤ cost G p X D y := by
    have hv := hh _ ⟨X, y, hx, rfl⟩
    rw [Fintype.sum_sum_type] at hv
    simpa only [out, Sum.elim_inl, Sum.elim_inr, mul_neg, Finset.sum_neg_distrib, neg_add_eq_sub]
      using! hv
  refine ⟨D, fun a ↦ hd _, fun j ↦ hd _, ?_, ?_, ?_⟩
  · obtain ⟨a | j, h⟩ := hne
    · exact Or.inl ⟨a, h⟩
    · exact Or.inr ⟨j, h⟩
  · intro j
    let X : Axis ℝ m := ⟨Pi.single j 1, 0⟩
    have hq := minimum_nonneg (X := X) ht D hn
      (fun i ↦ by simp [X, Pi.single_apply]; split <;> norm_num)
      (fun _ ↦ le_rfl) (fun _ _ ↦ rfl)
    simpa [minimum, X, Pi.single_apply] using hq
  · intro j hj
    let X : Axis ℝ m := ⟨0, Pi.single j 1⟩
    have hq := minimum_nonneg (X := X) ht D hn (fun _ ↦ le_rfl)
      (fun i ↦ by simp [X, Pi.single_apply]; split <;> norm_num) (fun i hi ↦ by
        have hne : i ≠ j := fun he ↦ hi (he.symm ▸ hj)
        simp [X, hne])
    simpa [minimum, X, Pi.single_apply] using hq

/-- A position set is possible exactly when no nonnegative multipliers
block it. The grid and measure are held fixed on both sides. -/
theorem possible_iff (ht : ∀ i, 0 < G.t i) :
    Possible G p S ↔ ¬ ∃ D, Blocks G p D S := by
  constructor
  · rintro ⟨X, hx, hs⟩ ⟨D, hd⟩
    exact hd.impossible G p X D (fun j ↦ (hs j).mp) hx
  · intro hn
    apply possible_of_output ht
    by_contra ho
    obtain ⟨d, hd, hp, hh⟩ := separate (convex_outputs G p) (zero_outputs G p) ho
    exact hn (of_prices ht d hd hp hh)

end

end SPR.General.Split
