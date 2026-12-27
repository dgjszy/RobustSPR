import SPR.N9.EndPair.Cap

/-!
# Signs of the four large-coordinate products beyond both last roots
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

theorem weak_eval (e : Bool) (x : ℝ) :
    (C.A.P e).eval x = (C.A.P e).coeff 4 *
      ((x-C.A.w (level e 0))*(x-C.A.w (level e 1))*
       (x-C.A.w (level e 2))*(x-C.A.w (level e 3))) := by
  simpa only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four] using
    congrArg (eval x) (C.weak_fact e)

theorem weak_pos (e : Bool) {x : ℝ} (h : C.z < x) : 0 < (C.A.P e).eval x := by
  rw [C.weak_eval]
  have hz (j : Fin 4) : 0 < x-C.A.w (level e j) := by
    apply sub_pos.mpr
    have hh : level e j ≤ 8 := by cases e <;> simp [level] <;> omega
    rcases hh.eq_or_lt with he|he
    · rw [he]; exact h
    exact (C.wm _ 8 (by simp [level]; omega) he le_rfl).trans h
  exact mul_pos (C.lead e) (mul_pos (mul_pos (mul_pos (hz 0) (hz 1)) (hz 2)) (hz 3))

theorem F_pos (u : Bool) {x : ℝ} (h : C.W < x) : 0 < (C.F u).eval x := by
  rw [F,C.edge_eval false u (Or.inl rfl)]
  have hz (j : Fin 4) : 0 < x-C.A.z false u j := by
    apply sub_pos.mpr
    exact (C.band false u true true j 3 (by decide)
      (by simp [level]; omega)).trans h
  exact mul_pos (C.Fp u) (mul_pos (mul_pos (mul_pos (hz 0) (hz 1)) (hz 2)) (hz 3))

theorem H_pos {x : ℝ} (h : C.W < x) : 0 < (C.H true).eval x := by
  rw [H,C.edge_eval true true (Or.inr rfl)]
  have kn := C.KN.trans (C.NW.trans h)
  exact mul_pos C.θp (mul_pos (mul_pos (mul_pos (sub_pos.mpr (C.ξK.trans kn))
    (sub_pos.mpr kn)) (sub_pos.mpr (C.NW.trans h))) (sub_pos.mpr h))

theorem H_neg {x : ℝ} (h : C.W < x) : (C.H false).eval x < 0 := by
  rw [C.cubic_at]
  have gx := C.γN.trans (C.NW.trans h)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos C.μp)
    (mul_pos (mul_pos (sub_pos.mpr (C.ηB.trans (C.Bγ.trans gx)))
      (sub_pos.mpr (C.Bγ.trans gx))) (sub_pos.mpr (C.LN.trans (C.NW.trans h))))

end Chart

end
end SPR.N9.EndPair
