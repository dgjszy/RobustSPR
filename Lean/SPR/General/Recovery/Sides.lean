import SPR.General.Recovery.Ray

/-!
# Positive tests and boundary directions of the two axes
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox n} {x y e o t : ℝ}

/-- Pick the lower axis endpoint when testing with a positive coefficient. -/
def Pick (x e : ℝ) : Prop := (0 ≤ x ∧ e = -1) ∨ (x ≤ 0 ∧ e = 1)

theorem Pick.abs (h : Pick x e) : |e| ≤ 1 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num

private theorem Pick.le {f r a : ℝ} (h : Pick x e) (h' : |a - f| ≤ r) :
    x * (f + e * r) ≤ x * a := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp h').1]) h
  exact mul_le_mul_of_nonpos_left (by linarith [(abs_le.mp h').2]) h

theorem accept_iff (hn : 1 ≤ n) (ht : 0 < t) (he : Pick x e) (ho : Pick y o) :
    Accept K t x y ↔
      0 < x * (evenAxis (point K e o)).eval t + y * (oddAxis (point K e o)).eval t := by
  refine ⟨fun h ↦ h _ (point_mem K he.abs ho.abs), fun h a ha ↦ h.trans_le ?_⟩
  apply add_le_add
  · change x * (axisPoly 0 (point K e o)).eval t ≤ x * (axisPoly 0 a).eval t
    rw [point_eval hn (by decide), if_pos rfl]
    exact he.le (in_interval hn (by decide : 0 ≤ 1) ha ht.le)
  change y * (axisPoly 1 (point K e o)).eval t ≤ y * (axisPoly 1 a).eval t
  rw [point_eval hn (by decide), if_neg (by decide)]
  exact ho.le (in_interval hn (by decide : 1 ≤ 1) ha ht.le)

/-- All strict linear tests agree at this squared frequency. -/
def Same (K J : RawBox n) (t : ℝ) : Prop :=
  ∀ x y, Accept K t x y ↔ Accept J t x y

theorem Same.symm (h : Same K J t) : Same J K t := fun x y ↦ (h x y).symm

private theorem boundary (hn : 1 ≤ n) (ht : 0 < t) (h : Same K J t)
    (he : Pick x e) (ho : Pick y o)
    (hz : x * (evenAxis (point K e o)).eval t + y * (oddAxis (point K e o)).eval t = 0) :
    x * (evenAxis (point J e o)).eval t + y * (oddAxis (point J e o)).eval t ≤ 0 := by
  apply le_of_not_gt
  rw [← accept_iff hn ht he ho, ← h, accept_iff hn ht he ho, hz]
  exact lt_irrefl _

/-- If the same corners with the same orientation give bounding rays,
the determinant between them vanishes. -/
theorem flat (hn : 1 ≤ n) (ht : 0 < t) (h : Same K J t) {u : ℝ} (hu : u ≠ 0)
    (hk : Pick (u * (oddAxis (point K e o)).eval t) e ∧
      Pick (-(u * (evenAxis (point K e o)).eval t)) o)
    (hj : Pick (u * (oddAxis (point J e o)).eval t) e ∧
      Pick (-(u * (evenAxis (point J e o)).eval t)) o) :
    (oddAxis (point K e o)).eval t * (evenAxis (point J e o)).eval t =
      (evenAxis (point K e o)).eval t * (oddAxis (point J e o)).eval t := by
  have h₁ := boundary hn ht h hk.1 hk.2 (by ring)
  have h₂ := boundary hn ht h.symm hj.1 hj.2 (by ring)
  apply mul_left_cancel₀ hu
  linarith only [h₁, h₂]

end
end SPR.General.Recovery
