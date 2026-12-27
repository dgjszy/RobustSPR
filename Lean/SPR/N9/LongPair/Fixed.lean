import SPR.N9.LongPair.Recover

/-!
# No change when the first pole is fixed
-/
namespace SPR.N9.LongPair.Chart
noncomputable section

open Polynomial Bands Ratio Shift
variable (C : Chart)

theorem unmoved (h : C.start = C.ρ) : C.Lp = joint C.box C.num := by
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
  have hj : C.J = C.F true*C.H true := by
    apply Polynomial.funext
    intro t
    rw [C.new_value,C.old_value,hk,one_mul,farPole,hw]
    simp only [h]
  rw [C.cross,C.original,hj]

end
end SPR.N9.LongPair.Chart
