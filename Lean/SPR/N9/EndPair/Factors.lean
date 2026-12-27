import SPR.N9.EndPair.Top

/-!
# The weak quartics and the three full edge factorizations
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

theorem weak (e : Bool) (i : Fin 4) :
    (C.A.P e).eval (C.A.w (level e i)) = 0 := by
  have h : 9-level e i = level (!e) i.rev := by
    have := Shift.invert_level e i
    omega
  simp only [A,Data.flip,h]
  rw [reflected (C.M.deg _) (C.M.wp (level (!e) i.rev) (by simp [level]; omega)
    (by unfold level; cases e <;> simp <;> omega)),C.M.weak,mul_zero]

theorem weak_fact (e : Bool) :
    C.A.P e = Polynomial.C ((C.A.P e).coeff 4) * nodeProduct (fun j => C.A.w (level e j)) := by
  have hm : StrictMono (fun j => C.A.w (level e j)) := by
    intro i j hij
    apply C.wm <;> unfold level <;> cases e <;> simp <;> omega
  exact Shift.factor hm.injective (C.deg e) (C.weak e)

theorem factor (e u : Bool) (h : e = false ∨ u = true) :
    C.A.A e u = Polynomial.C ((C.A.A e u).coeff 4) * nodeProduct (C.A.z e u) := by
  have hm : StrictMono (C.A.z e u) := by
    intro i j hij
    exact C.band e u e u i j (h.imp_right Or.inl) (by unfold level; omega)
  exact Shift.factor hm.injective (C.edge e u) (fun i => C.root e u i (h.imp_right Or.inl))

theorem H_fact : C.H false = Polynomial.C (-C.μ) *
    ((X-Polynomial.C C.η)*(X-Polynomial.C C.B)*(X-Polynomial.C C.L)) := by
  let z : Fin 3 → ℝ := fun k => C.A.z true false k.castSucc
  have hm : StrictMono z := by
    intro i j hij
    apply C.band
    · exact Or.inr (Or.inr (show j.val < 3 from j.isLt))
    simp only [level,Fin.val_castSucc]
    omega
  have hh := Shift.factor hm.injective C.cubic (fun j => C.root true false j.castSucc
    (Or.inr (Or.inr (show j.val < 3 from j.isLt))))
  rw [μ,neg_neg]
  simpa only [nodeProduct,Fin.prod_univ_three,mul_assoc] using! hh

end Chart

end
end SPR.N9.EndPair
