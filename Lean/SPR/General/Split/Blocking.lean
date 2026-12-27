import SPR.General.Split.Axis

/-!
# Obstructions for a prescribed set of moving powers

After weighting the column inequalities and subtracting the separator
margins, the minimum over every interval of test values can be evaluated
exactly. Lower ends and half widths then contribute separately.
-/

namespace SPR.General.Split

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {h r m : ℕ} (G : Grid R h r) (p : ℕ) (X : Axis R m) (D : Dual R h m)

/-- The weighted sum of column costs less the weighted separator margins. -/
def cost (y : Fin r → R) : R :=
  (∑ j, D.β j * column G p y j) - ∑ a, D.α a * gap G p X a

/-- The result of minimizing the weighted sum independently at every node. -/
def minimum : R := ∑ j, (X.lo j * base G p D j + X.w j * extra G p D j)

omit [IsStrictOrderedRing R] [LinearOrder R] in
theorem cost_eq (y : Fin r → R) :
    cost G p X D y = (∑ i, price G p D i * y i) - ∑ a, D.α a * gap G p X a := by
  simp only [cost, column, price, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

omit [IsStrictOrderedRing R] in
private theorem minimum_term (j : Fin m) :
    X.lo j * base G p D j + X.w j * extra G p D j =
    (∑ i, (price G p D i * ((X.lo j + X.w j) * (-G.t i) ^ j.val) -
      |price G p D i| * (X.w j * G.t i ^ j.val))) -
    ∑ a, D.α a * (sign p a.val * ((X.lo j + X.w j) * (-G.d a) ^ j.val) -
      X.w j * G.d a ^ j.val) := by
  simp only [extra, base]
  have h1 : ∀ u v w z : R, X.lo j * (u - v) + X.w j * (u - v + (w - z)) =
      ((X.lo j + X.w j) * u - X.w j * z) - ((X.lo j + X.w j) * v - X.w j * w) := by
    intros
    ring
  rw [h1]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intros
    ring
  · apply Finset.sum_congr rfl
    intros
    ring

omit [IsStrictOrderedRing R] in
theorem minimum_eq :
    minimum G p X D =
    (∑ i, (price G p D i * X.value (G.t i) - |price G p D i| * X.radius (G.t i))) -
      ∑ a, D.α a * gap G p X a := by
  unfold minimum
  simp_rw [minimum_term]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [Axis.value, Axis.radius, Finset.mul_sum, Finset.sum_sub_distrib]
  · rw [Finset.sum_comm]
    simp only [gap, Axis.value, Axis.radius, Finset.mul_sum, Finset.sum_sub_distrib,
      mul_sub]

theorem minimum_le {y : Fin r → R} (hy : InBands G X y) :
    minimum G p X D ≤ cost G p X D y := by
  rw [minimum_eq, cost_eq]
  refine sub_le_sub ?_ le_rfl
  apply Finset.sum_le_sum
  intro i _
  have he := (abs_le.mp ((abs_mul (price G p D i) (y i - X.value (G.t i))).trans_le
    (mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)))).1
  rw [mul_sub] at he
  linarith only [he]

/-- Without strict margins a positive contribution from the lower ends
can only be offset by a strictly positive width at a negative entry. -/
theorem Forces.positive {k : Fin m} (hd : Forces G p D k) (hf : Fits G p X) :
    0 < X.w k := by
  obtain ⟨ha, hb, hc, he⟩ := hd
  obtain ⟨hl, hw, hg, y, hy, hj⟩ := hf
  have hcost : cost G p X D y ≤ 0 := by
    apply sub_nonpos.mpr
    exact (Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hb j) (hj j)).trans
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (ha a) (hg a))
  by_contra! hn
  have hm : 0 < minimum G p X D := by
    apply Finset.sum_pos _ ⟨k, Finset.mem_univ k⟩
    intro j _
    refine add_pos_of_pos_of_nonneg (mul_pos (hl j) (hc j)) ?_
    by_cases h : j = k
    · rw [h, le_antisymm hn (hw k), zero_mul]
    · exact mul_nonneg (hw j) (he j h)
  exact hm.not_ge ((minimum_le G p X D hy).trans hcost)

/-- The ordinary obstruction requires strict margins, but no strict lower cost. -/
theorem Blocks.impossible {S : Set (Fin m)} (hd : Blocks G p D S)
    (hs : ∀ j, 0 < X.w j → j ∈ S) (hf : StrictFits G p X) : False := by
  obtain ⟨ha, hb, hne, hc, he⟩ := hd
  obtain ⟨hl, hw, hg, y, hy, hj⟩ := hf
  have hm : 0 ≤ minimum G p X D := by
    apply Finset.sum_nonneg
    intro j _
    refine add_nonneg (mul_nonneg (hl j).le (hc j)) ?_
    rcases (hw j).eq_or_lt with ht | ht
    · rw [← ht, zero_mul]
    · exact mul_nonneg ht.le (he j (hs j ht))
  have hcost := hm.trans (minimum_le G p X D hy)
  have hu (a) (_ : a ∈ Finset.univ) := mul_nonneg (ha a) (hg a).le
  have hv (j) (_ : j ∈ Finset.univ) := mul_nonpos_of_nonneg_of_nonpos (hb j) (hj j).le
  apply (sub_neg.mpr _).not_ge hcost
  rcases hne with ⟨a, ht⟩ | ⟨j, ht⟩
  · exact (Finset.sum_nonpos hv).trans_lt (Finset.sum_pos' hu
      ⟨a, Finset.mem_univ _, mul_pos ht (hg a)⟩)
  · exact (Finset.sum_neg' hv ⟨j, Finset.mem_univ _,
      mul_neg_of_pos_of_neg ht (hj j)⟩).trans_le (Finset.sum_nonneg hu)

end SPR.General.Split
