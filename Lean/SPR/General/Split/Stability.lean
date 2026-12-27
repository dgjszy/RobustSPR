import SPR.General.Split.Intervals

/-!
# Simultaneous signs imply stability of the entire box

Interlaced roots give positive residues in both parity cases. The number
of positive roots supplied by the cuts exhausts the two degree bounds,
so no root count or positivity assumption on the other side is needed.
-/

namespace SPR.General.Split

open Polynomial WideBoxes RadiusBound

noncomputable section

private theorem factor_comp {m : ℕ} (x : Fin m → ℝ) :
    (∏ i, (C (x i) - X) : ℝ[X]).comp (-X) = ∏ i, (X + C (x i)) := by
  rw [Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  simp [sub_eq_add_neg, add_comm]

private theorem even_order {m : ℕ} (e : Fin (m + 1) → ℝ) (o : Fin m → ℝ)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (he : ∀ i, 0 < e i) (hm : StrictMono e)
    (hi : ∀ i, e i.castSucc < o i ∧ o i < e i.succ) :
    IsHurwitz (assemble (C A * ∏ i, (C (e i) - X)) (C B * ∏ i, (C (o i) - X))) := by
  let c := B / A
  let P := ∏ i, (X + C (e i))
  let Q := ∏ i, (X + C (o i))
  have hd : (C c * Q).degree < (m + 1 : ℕ) := by
    have hd' : Q.natDegree = m := by
      unfold Q
      rw [natDegree_prod_of_monic _ _ (fun i _ ↦ by
        simpa only [map_neg, sub_neg_eq_add] using monic_X_sub_C (-(o i)))]
      simp
    have hle : (C c * Q).natDegree ≤ m := (natDegree_C_mul_le c Q).trans_eq hd'
    exact (degree_le_of_natDegree_le hle).trans_lt (by exact_mod_cast Nat.lt_succ_self m)
  have hr := hurwitz_of_positive_residues e he hm.injective (C c * Q) hd
    (positive_residues_of_interlacing e o hm hi (div_pos hB hA))
  have hs : assemble (C A * ∏ i, (C (e i) - X)) (C B * ∏ i, (C (o i) - X)) =
      C A * (P.comp (X ^ 2) + X * (C c * Q).comp (X ^ 2)) := by
    unfold assemble
    rw [mul_comp, mul_comp, C_comp, C_comp, factor_comp, factor_comp]
    change expand ℝ 2 (C A * P) + X * expand ℝ 2 (C B * Q) = _
    simp only [expand_eq_comp_X_pow, mul_comp, C_comp]
    have hAc : C A * C c = C B := by
      rw [← map_mul, show A * c = B by unfold c; field_simp]
    rw [← hAc]
    ring
  rw [hs]
  intro z hz
  simp only [IsRoot, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C] at hz
  have hA' : (algebraMap ℝ ℂ) A ≠ 0 := by
    rw [Complex.coe_algebraMap]
    exact_mod_cast hA.ne'
  exact hr z ((mul_eq_zero.mp hz).resolve_left hA')

/-- For equal counts the final root is odd. For unequal counts the final
root is even. In both cases the amplitudes are arbitrary positive reals. -/
private theorem by_counts {u v : ℕ} (e : Fin u → ℝ) (o : Fin v → ℝ)
    (hu : 0 < u) (hc : u = v ∨ u = v + 1)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (he : ∀ i, 0 < e i) (hm : StrictMono e)
    (h1 : ∀ i j, i.val ≤ j.val → e i < o j) (h2 : ∀ i j, j.val < i.val → o j < e i) :
    IsHurwitz (assemble (C A * ∏ i, (C (e i) - X)) (C B * ∏ i, (C (o i) - X))) := by
  rcases hc with rfl | rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    exact Loss.odd_stable_of_interlacing e o hA hB he hm
      (fun i ↦ ⟨h1 _ _ le_rfl, h2 _ _ i.castSucc_lt_succ⟩) (h1 _ _ le_rfl)
  · exact even_order e o hA hB he hm (fun _ ↦ ⟨h1 _ _ le_rfl, h2 _ _ (Nat.lt_succ_self _)⟩)

variable {n r : ℕ} {K : RawBox n} {G : Grid ℝ (n - 2) r}

/-- Strict signs at the internal cuts suffice for all sources of the box. -/
theorem stable_of_separated (hn : 2 ≤ n) (hg : G.Regular) (he : Separated G K 0)
    (ho : Separated G K 1) : K.Stable := by
  intro a ha
  have hn' : 1 ≤ n := by omega
  choose e he' ze using cell_root hn' zero_le_one ha hg he
  choose o ho' zo using cell_root hn' le_rfl ha hg ho
  have pe (i) := (he' i).1
  have po (i) := (ho' i).1
  have me : StrictMono e := by
    intro i j hij
    exact (he' i).lt (he' j) (by omega) (by omega)
  have mo : StrictMono o := by
    intro i j hij
    exact (ho' i).lt (ho' j) (by omega) (by omega)
  obtain ⟨A, hA, ef⟩ :=
    positive_factors (axis_zero hn' zero_le_one ha) (evenAxis_degree_le ha.1.le) pe me ze
  obtain ⟨B, hB, ofac⟩ :=
    positive_factors (axis_zero hn' le_rfl ha) (oddAxis_degree_le ha.1.le) po mo zo
  change evenAxis a = _ at ef
  change oddAxis a = _ at ofac
  rw [← assemble_axes a, ef, ofac]
  refine by_counts e o (by omega) (by omega) hA hB pe me ?_ ?_
  · intro i j hij
    exact (he' i).lt (ho' j) (by omega) (by omega)
  · intro i j hij
    exact (ho' j).lt (he' i) (by omega) (by omega)

/-- The full physical conclusion includes exclusion of every weak direction. -/
theorem StrictBoth.sound (hf : StrictBoth G K) (hn : 2 ≤ n) (hg : G.Regular) :
    K.Stable ∧ K.NegativeTests := by
  have hs := stable_of_separated hn hg hf.1.2.2.1 hf.2.2.2.1
  exact ⟨hs, hf.negative (by omega) hg hs⟩

end

end SPR.General.Split
