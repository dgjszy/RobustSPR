import SPR.N9.EndPair.Highest
import SPR.N9.EndPair.PinSigns
import SPR.N9.EndPair.BandSigns

/-!
# The eight remaining factors in the two upper readings
-/
namespace SPR.N9.EndPair.Chart
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View
variable (C : Chart)

def mid (t : ℝ) := C.weight*((t-C.π)*(t-C.γ)*(t-C.δ)*((t-C.ξ)*(t-C.K)*(t-C.N)))

theorem old_value (t : ℝ) :
    (C.F true*C.H true).eval t = (t-C.ρ)*(t-C.W)*C.mid t := by
  rw [eval_mul,F,H,C.factor false true (Or.inl rfl),C.factor true true (Or.inr rfl)]
  simp only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four]
  unfold mid weight F H ρ π γ δ ξ K N W
  ring

theorem new_value (t : ℝ) :
    C.newJ.eval t = C.move.k*((t-C.start)*(t-C.farPole))*C.mid t := by
  rw [newJ,Coupled.value,mid]
  ring

theorem weight_pos : 0 < C.weight := mul_pos (C.Fp _) C.θp

theorem same {t : ℝ} (h : t = C.v ∨ t = C.f) :
    C.Lp.eval t = (C.base).eval t := by
  rw [C.cross,C.original,eval_add,eval_add,eval_mul (p := C.newJ),
    eval_mul (p := C.F true * C.H true),
    C.old_value,C.new_value]
  rcases h with rfl | rfl
  · rw [C.move.first]
  rw [C.move.next]



/-- The other six roots of the upper product are unchanged. -/
theorem on_upper {x : ℝ} (h : C.mid x = 0) :
    C.Lp.eval x = (C.base).eval x := by
  rw [C.cross,C.original,eval_add,eval_add,eval_mul (p := C.newJ),
    eval_mul (p := C.F true * C.H true),C.old_value,C.new_value,h]
  ring

theorem kept {x : ℝ} (h : (C.sheet false false).eval x = 0) :
    C.Lp.eval x = (C.base).eval x := by
  rw [C.cross,C.original,eval_add,eval_add,eval_mul (p := C.newJ),
    eval_mul (p := C.F true * C.H true),h,mul_zero,mul_zero]

theorem transfer {x : ℝ} {s : Bool}
    (h : (C.F false*C.H false*C.sheet true true).eval x = 0)
    (hp : 0 < (x-C.ρ)*(x-C.W) * ((x-C.start)*(x-C.farPole)))
    (hs : Signed s ((C.base).eval x)) : Signed s (C.Lp.eval x) := by
  rw [C.original,eval_add,h,zero_add,eval_mul,C.old_value,mul_assoc] at hs
  rw [C.cross,eval_add,h,zero_add,eval_mul,C.new_value,mul_assoc]
  apply hs.of_product
  have hn := right_ne_zero_of_mul hs.ne
  have he := mul_pos (mul_pos hp C.move.pos) (sq_pos_of_ne_zero hn)
  convert he using 1
  ring

theorem inside {x : ℝ} (hx : C.start < x) (ht : x ≤ C.q) :
    0 < (x-C.ρ)*(x-C.W) * ((x-C.start)*(x-C.farPole)) :=
  mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (sub_pos.mpr (C.start_bounds.1.trans_lt hx)) (sub_neg.mpr (ht.trans_lt C.qW)))
    (mul_neg_of_pos_of_neg (sub_pos.mpr hx) (sub_neg.mpr (ht.trans_lt C.move.pw)))

theorem front {x : ℝ} (hx : x < C.ρ) :
    0 < (x-C.ρ)*(x-C.W) * ((x-C.start)*(x-C.farPole)) := by
  have hu := (hx.trans_le C.start_bounds.1).trans C.start_bounds.2
  have hq := hu.trans (C.ξv.trans (C.vf.trans (C.fp₀.trans C.pq)))
  exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hx) (sub_neg.mpr (hq.trans C.qW)))
    (mul_pos_of_neg_of_neg (sub_neg.mpr (hx.trans_le C.start_bounds.1))
      (sub_neg.mpr (hq.trans C.move.pw)))



theorem unmoved (h : C.start = C.ρ) : C.Lp = C.base := by
  have v := C.move.first
  have f := C.move.next
  simp only [h] at v f
  rw [mul_left_comm] at v f
  have hr := C.ρη.trans (C.ηξ.trans C.ξv)
  have he := mul_left_cancel₀ (sub_ne_zero.mpr hr.ne') v
  have ht := mul_left_cancel₀ (sub_ne_zero.mpr (hr.trans C.vf).ne') f
  have hk : C.move.k = 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr C.vf.ne)
    linarith only [he,ht]
  rw [hk,one_mul] at he
  have hw : C.move.w = C.W := by linarith only [he]
  have hj : C.newJ = C.F true*C.H true := by
    apply Polynomial.funext
    intro t
    rw [C.new_value,C.old_value,hk,one_mul,farPole,hw]
    simp only [h]
  rw [C.cross,C.original,hj]


end
end SPR.N9.EndPair.Chart
