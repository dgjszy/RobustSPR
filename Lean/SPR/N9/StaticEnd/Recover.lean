import SPR.N9.StaticEnd.Pack
import SPR.N9.StaticEnd.Box

/-!
# Both orientations of a static nine-mark obstruction

There is no source-box parameter. The absolute normalization of the
physical odd axis is retained. Reversing twice restores the actual
axes including their leading coefficients.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial Shift SPR.General SPR.General.Loss SPR.N8.View Bands
variable {D : Data} {K : Box 9} {rev : Bool}

/-- The two possible locations of the monic coefficient. -/
def unitTop (D : Data) (rev : Bool) :=
  ∀ u, (D.A (!rev) u).coeff (if rev then 0 else 4) = 1

theorem located (hm : matchesBox K D rev) : unitTop D rev := by
  unfold matchesBox at hm
  intro u
  cases rev
  · rw [hm]
    exact Transport.top_odd K u
  · rw [hm]
    change ((edge K true u).reflect 4).coeff 0 = 1
    rw [coeff_reflect, show revAt 4 0 = 4 by rfl, Transport.top_odd]

theorem sorted (h : D.Valid) (e : Bool) (k : ℕ) :
    (D.A e false).coeff k ≤ (D.A e true).coeff k := by
  have hw := h.widths e k
  rwa [Data.W, coeff_sub, sub_nonneg] at hw

theorem start_pos (h : D.Valid) (e u : Bool) : 0 < (D.A e u).eval 0 := by
  rw [h.edge_eval]
  simp only [zero_sub]
  have hn (k : Fin 4) := neg_neg_of_pos (h.zpos e u k)
  exact mul_pos (h.top e u) (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (hn 0) (hn 1)) (hn 2)) (hn 3))

def straight (h : D.Valid) (hu : unitTop D false) : Pack where
  A := D.A
  z := D.z
  deg := h.deg
  top := h.top
  monic := hu
  widths := sorted h
  pos := h.zpos
  root := h.root
  bands := h.bands
  order := fun e i => (h.order e i).le

def reversed (h : D.Valid) (hu : unitTop D true) : Pack where
  A e u := (D.A (!e) u).reflect 4
  z e u i := (D.z (!e) u i.rev)⁻¹
  deg e u := natDegree_reflect_le.trans (max_le le_rfl (h.deg _ _))
  top := by
    intro e u
    rw [coeff_reflect, show revAt 4 4 = 0 by rfl, coeff_zero_eq_eval_zero]
    exact start_pos h _ _
  monic := by
    intro u
    rw [coeff_reflect, show revAt 4 4 = 0 by rfl]
    exact hu u
  widths := by
    intro e k
    rw [coeff_reflect, coeff_reflect]
    exact sorted h _ _
  pos := fun e u i => inv_pos.mpr (h.zpos _ _ _)
  root := by
    intro e u i
    rw [reflected (h.deg _ _) (h.zpos _ _ _), h.root, mul_zero]
  bands := by
    intro e u f v i j hij
    have hi := invert_level e i
    have hj := invert_level f j
    exact (inv_lt_inv₀ (h.zpos _ _ _) (h.zpos _ _ _)).mpr
      (h.bands (!f) v (!e) u j.rev i.rev (by omega))
  order := by
    intro e i
    have he : early i.rev = !early i := by fin_cases i <;> decide
    have hh := h.order (!e) i.rev
    rw [he, Bool.not_not] at hh
    exact ((inv_lt_inv₀ (h.zpos _ _ _) (h.zpos _ _ _)).mpr hh).le

theorem rebuild (h : D.Valid) (hu : unitTop D rev) :
    ∃ K : Box 9, K.Stable ∧ matchesBox K D rev := by
  cases rev
  · let M := straight h hu
    refine ⟨M.box, M.stable, ?_⟩
    unfold matchesBox
    funext e u
    exact (M.physical e u).symm
  · let M := reversed h hu
    refine ⟨M.box, M.stable, ?_⟩
    unfold matchesBox
    funext e u
    change D.A e u = (edge M.box (!e) u).reflect 4
    rw [M.physical]
    change D.A e u = ((D.A (!(!e)) u).reflect 4).reflect 4
    rw [Bool.not_not, reflect_reflect]

theorem failure (h : D.Valid) (hn : Nine D) (hu : unitTop D rev) :
    ¬ SPR.General.P 9 := by
  obtain ⟨K,hs,hm⟩ := rebuild h hu
  exact fun hp => impossible h hn hs hm (hp K hs)

end
end SPR.N9.StaticEnd
