import SPR.General.Recovery.Sides

/-!
# An endpoint linear functional for each direction
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- Endpoint arrays are unconstrained while taking linear combinations. -/
abbrev Ends (n : ℕ) := RowSpace n × RowSpace n

def ends (K : RawBox n) : Ends n := (K.lower,K.upper)

/-- Contribution of one parity to a minimizing direction. -/
def half (p : ℕ) (t x : ℝ) (u : Ends n) : ℝ :=
  x * (part n p u.1 u.2).value t - |x| * (part n p u.1 u.2).radius t

private theorem half_add (p : ℕ) (t x : ℝ) (u v : Ends n) :
    half p t x (u + v) = half p t x u + half p t x v := by
  unfold half Axis.value Axis.radius
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [part,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  ring

private theorem half_smul (p : ℕ) (t x r : ℝ) (u : Ends n) :
    half p t x (r • u) = r * half p t x u := by
  unfold half Axis.value Axis.radius
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [part,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  ring

/-- The minimum over the source rectangle for fixed x and y depends
linearly on the two endpoint arrays, including their leading entries. -/
def test (n : ℕ) (t x y : ℝ) : Ends n →ₗ[ℝ] ℝ where
  toFun u := half 0 t x u + half 1 t y u
  map_add' u v := by rw [half_add,half_add]; ring
  map_smul' r u := by rw [half_smul,half_smul]; simp [mul_add]

variable {t x y : ℝ}

theorem test_continuous (K : RawBox n) (t : ℝ) {x y : ℝ → ℝ}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun r ↦ test n t (x r) (y r) (ends K)) := by
  change Continuous (fun r ↦ half 0 t (x r) (ends K) + half 1 t (y r) (ends K))
  unfold half
  fun_prop

private theorem choose_side (x : ℝ) : ∃ e, Pick x e := by
  rcases le_total 0 x with h | h
  · exact ⟨-1,Or.inl ⟨h,rfl⟩⟩
  exact ⟨1,Or.inr ⟨h,rfl⟩⟩

private theorem on_edge (x a r e : ℝ) (h : Pick x e) :
    x * a - |x| * r = x * (a + e * r) := by
  rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · rw [abs_of_nonneg h]; ring
  rw [abs_of_nonpos h]
  ring

theorem reaches (K : RawBox n) (hn : 1 ≤ n) (t x y : ℝ) :
    ∃ a, K.Contains a ∧ test n t x y (ends K) =
      x * (evenAxis a).eval t + y * (oddAxis a).eval t := by
  obtain ⟨e,he⟩ := choose_side x
  obtain ⟨o,ho⟩ := choose_side y
  refine ⟨_,point_mem K he.abs ho.abs,?_⟩
  change half 0 t x (ends K) + half 1 t y (ends K) =
    x * (axisPoly 0 _).eval t + y * (axisPoly 1 _).eval t
  rw [point_eval hn (by decide),point_eval hn (by decide),if_pos rfl,if_neg (by decide)]
  unfold half ends
  rw [on_edge _ _ _ _ he,on_edge _ _ _ _ ho]

private theorem estimate {a f r : ℝ} (h : |a - f| ≤ r) (x : ℝ) :
    x * f - |x| * r ≤ x * a := by
  have h₀ := (abs_le.mp (show |x * (a - f)| ≤ |x| * r by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _))).1
  linarith only [h₀]

theorem test_le (hn : 1 ≤ n) (ht : 0 < t) (ha : K.Contains a) (x y : ℝ) :
    test n t x y (ends K) ≤ x * (evenAxis a).eval t + y * (oddAxis a).eval t :=
  add_le_add (estimate (in_interval hn (by decide : 0 ≤ 1) ha ht.le) x)
    (estimate (in_interval hn (by decide : 1 ≤ 1) ha ht.le) y)

theorem test_pos (hn : 1 ≤ n) (ht : 0 < t) :
    0 < test n t x y (ends K) ↔ Accept K t x y := by
  refine ⟨fun h _ ha ↦ h.trans_le (test_le hn ht ha x y),fun h ↦ ?_⟩
  obtain ⟨a,ha,he⟩ := reaches K hn t x y
  rw [he]
  exact h _ ha

end
end SPR.General.Recovery
