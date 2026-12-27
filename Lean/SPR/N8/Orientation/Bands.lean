import SPR.N8.Orientation.Nodes

/-!
# All seven oriented root bands of the true endpoint axes

The twenty-one ordered root events including midpoints reverse exactly.
In particular all comparisons with chosen endpoints transport even
when two different contacts use different corners.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

namespace View

/-- Read the even or odd endpoint back in the original box. -/
def side (d : Bool) (j : Fin 7) (e : Bool) := if j.val % 2 = 0 then e else swap d e

theorem root_index (d : Bool) (j : Fin 7) (e : Bool) :
    rootIndex (idx d j) (side d j e) = idx d (rootIndex j e) := by
  cases d <;> fin_cases j <;> cases e <;> rfl

theorem chosen_side (d : Bool) (j : Fin 7) {r : ℕ} (hr : r < 8) :
    side d j (chosen (turn d r) j) = chosen r (idx d j) := by
  have hp : (idx d j).val % 2 = j.val % 2 := by cases d <;> fin_cases j <;> rfl
  simp only [side,chosen,hp]
  split
  · exact turn_even d hr
  · exact turn_odd d hr

theorem oriented_strict {m : ℕ} (x : Fin m → ℝ) (hp : ∀ i, 0 < x i)
    (hx : StrictMono x) (d : Bool) : StrictMono (fun i ↦ coord d (x (idx d i))) := by
  cases d
  · exact hx
  · intro i j hij
    exact (inv_lt_inv₀ (hp i.rev) (hp j.rev)).mpr (hx (by simpa using hij))

end View

namespace Witness

variable {K : Box 8} (W : Witness K) (d : Bool)

/-- Oriented crossing of one of the two actual endpoint polynomials. -/
def band (j : Fin 7) (e : Bool) :=
  coord d (bandPoint W.stable (idx d j) (side d j e))

theorem band_pos (j : Fin 7) (e : Bool) : 0 < W.band d j e :=
  coord_pos d (bandPoint_pos W.stable _ _)

theorem band_lt {j l : Fin 7} {e o : Bool} (h : rootIndex j e < rootIndex l o) :
    W.band d j e < W.band d l o := by
  unfold band bandPoint
  rw [root_index,root_index]
  have hp (i : Fin 21) : 0 < sourceRootEvents K W.stable i :=
    lt_of_lt_of_le (firstEven_pos W.stable)
      ((sourceRootEvents_strictMono W.stable W.failed).monotone (Fin.zero_le i))
  exact oriented_strict _ hp (sourceRootEvents_strictMono W.stable W.failed) d h

/-- A row's source cell determines which of its own endpoint roots it
has crossed. Unselected endpoints have no assumed strict relation. -/
theorem band_cmp (i : Fin W.chart.rows) (j : Fin 7) :
    let r := cell W.chart W.left W.right d i
    let s := source W.chart W.left W.right d i
    (W.band d j (chosen r j) < W.atNode d i ↔ j.val < s) ∧
      (W.atNode d i < W.band d j (chosen r j) ↔ s ≤ j.val) := by
  dsimp only [cell,source,band,atNode]
  rw [chosen_side d _ (W.raw_cell_lt _)]
  have hh := W.actual.band_order W.stable W.failed W.cert (idx d i) (idx d j)
  cases d
  · exact hh
  · let e := chosen (W.chart.cell W.left W.right i.rev) j.rev
    change (bandPoint W.stable j.rev e < W.raw i.rev ↔ _) ∧
      (W.raw i.rev < bandPoint W.stable j.rev e ↔ _) at hh
    have hs := W.raw_source_lt i.rev
    have hp := bandPoint_pos W.stable j.rev e
    have hx := W.raw_pos i.rev
    simp only [coord,idx,turn,↓reduceIte] at hh ⊢
    rw [inv_lt_inv₀ hp hx,inv_lt_inv₀ hx hp,hh.1,hh.2]
    simp only [Fin.val_rev]
    omega

theorem band_even_zero (j : Fin 7) (e : Bool) (hj : j.val % 2 = 0) :
    (E K d e).eval (W.band d j e) = 0 := by
  have hp : (idx d j).val % 2 = 0 := by
    cases d
    · exact hj
    · change j.rev.val % 2 = 0
      rw [Fin.val_rev]
      omega
  have hx := bandEnd_root W.stable (idx d j) e
  rw [bandEnd, if_pos hp] at hx
  rw [band,side,if_pos hj,E]
  cases d
  · exact hx
  · simp only [ev,coord,↓reduceIte,reflected (end_degree K e).1
      (bandPoint_pos W.stable (idx true j) e),hx,mul_zero]

theorem band_odd_zero (j : Fin 7) (o : Bool) (hj : j.val % 2 ≠ 0) :
    (H K d o).eval (W.band d j o) = 0 := by
  have hp : (idx d j).val % 2 ≠ 0 := by
    cases d
    · exact hj
    · change j.rev.val % 2 ≠ 0
      rw [Fin.val_rev]
      omega
  have hx := bandEnd_root W.stable (idx d j) (swap d o)
  rw [bandEnd, if_neg hp] at hx
  rw [band,side,if_neg hj,H,od_eval d (end_degree K _).2 (bandPoint_pos W.stable _ _),hx]
  simp

end Witness
end
end SPR.N8
