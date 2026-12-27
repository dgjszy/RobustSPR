import SPR.N9.EndPair.Turn

/-!
# Across the opposite parity both blocks have the same factor signs
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

def side (e : Bool) (k j : Fin 4) := decide (level (!e) j < level e k)

private theorem weakCut (e u : Bool) (k j : Fin 4) :
    Signed (side e k j) (C.D.z e u k - C.D.w (level (!e) j)) := by
  cases e
  · rcases lt_or_ge j k with h|h
    · rw [show side false k j = true by simp [side,level]; omega]
      exact sub_pos.mpr ((C.M.cBetween u j).2 k h)
    rw [show side false k j = false by simp [side,level]; omega]
    apply sub_neg.mpr
    rcases h.eq_or_lt with rfl|hh
    · exact (C.M.cBetween u k).1
    exact (Split.separated C.M false u u hh).trans (C.M.cBetween u j).1
  rcases le_or_gt j k with h|h
  · rw [show side true k j = true by simp [side,level]; omega]
    apply sub_pos.mpr
    rcases h.eq_or_lt with rfl|hh
    · exact (C.M.xBetween u j).1
    exact (C.M.xBetween u j).1.trans (Split.separated C.M true u u hh)
  rw [show side true k j = false by simp [side,level]; omega]
  exact sub_neg.mpr ((C.M.xBetween u j).2 k h)

private theorem edgeCut (e u v : Bool) (k j : Fin 4) :
    Signed (side e k j) (C.D.z e u k - C.D.z (!e) v j) := by
  unfold side
  by_cases h : level (!e) j < level e k
  · rw [decide_eq_true h]
    exact sub_pos.mpr (C.M.bands _ _ _ _ _ _ h)
  rw [decide_eq_false h]
  exact sub_neg.mpr (C.M.bands _ _ _ _ _ _ (by cases e <;> simp [level] at * <;> omega))

def tint (e : Bool) (k : Fin 4) :=
  (((side e k 0 == side e k 1) == side e k 2) == side e k 3)

theorem weak_cross (e u : Bool) (k : Fin 4) :
    Signed (tint e k) ((C.D.P (!e)).eval (C.D.z e u k)) := by
  have ho : StrictMono (fun j ↦ C.D.w (level (!e) j)) := by
    intro i j hij
    apply C.M.wm <;> unfold level <;> cases e <;> simp <;> omega
  have he := Shift.factor ho.injective (C.M.deg (!e)) (C.M.weak (!e))
  change Signed _ ((C.M.D.P (!e)).eval _)
  rw [he,eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four]
  exact ((((C.weakCut e u k 0).mul (C.weakCut e u k 1)).mul (C.weakCut e u k 2)).mul
    (C.weakCut e u k 3)).left (C.M.lead _)

theorem true_cross (e u v : Bool) (k : Fin 4) :
    Signed (tint e k) ((C.D.A (!e) v).eval (C.D.z e u k)) := by
  rw [D,Split.edge_eval]
  exact ((((C.edgeCut e u v k 0).mul (C.edgeCut e u v k 1)).mul
    (C.edgeCut e u v k 2)).mul (C.edgeCut e u v k 3)).left (C.M.top _ _)

end Chart

end
end SPR.N9.EndPair
