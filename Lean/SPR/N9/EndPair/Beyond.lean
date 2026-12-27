import SPR.N9.EndPair.Exterior
import SPR.N9.TwinSlide.Overtake

/-!
# Positive-axis data to the right of the last weak root
-/
namespace SPR.N9.EndPair.Chart
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View
variable (C : Chart)

theorem wide (e : Bool) {x : ℝ} (hx : 0 < x) :
    (C.A.A e false).eval x < (C.A.A e true).eval x := by
  rw [← inv_inv x,A,Data.flip,reflected (C.M.edge _ _) (inv_pos.mpr hx),
    reflected (C.M.edge _ _) (inv_pos.mpr hx)]
  rw [inv_inv]
  exact mul_lt_mul_of_pos_left (C.gap (!e) (inv_pos.mpr hx).le) (pow_pos hx _)

theorem F_low {x : ℝ} (h : C.O < x) : 0 < (C.F false).eval x := by
  rw [F,C.edge_eval false false (Or.inl rfl)]
  have hz (j : Fin 4) : 0 < x-C.A.z false false j := by
    apply sub_pos.mpr
    rcases (Fin.le_last j).eq_or_lt with he|he
    · rw [he]; exact h
    exact (C.band false false false false j 3 (by decide)
      (by unfold level; omega)).trans h
  exact mul_pos (C.Fp false) (mul_pos (mul_pos (mul_pos (hz 0) (hz 1)) (hz 2)) (hz 3))

theorem H_low {x : ℝ} (h : C.N < x) : (C.H false).eval x < 0 := by
  rw [C.cubic_at]
  have gx := C.γN.trans h
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos C.μp)
    (mul_pos (mul_pos (sub_pos.mpr (C.ηB.trans (C.Bγ.trans gx)))
      (sub_pos.mpr (C.Bγ.trans gx))) (sub_pos.mpr (C.LN.trans h)))

end
end SPR.N9.EndPair.Chart
