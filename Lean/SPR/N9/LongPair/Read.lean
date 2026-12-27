import SPR.N9.LongPair.Points

/-!
# The moved product keeps all unchanged root and contact signs
-/
namespace SPR.N9.LongPair.Chart
noncomputable section

open Polynomial Bands Ratio Shift
variable (C : Chart)

theorem lower_point {x : ℝ} {s : Bool} (h : (C.F false*C.H false).eval x = 0)
    (hx : C.start < x) (ht : x ≤ C.q) (hs : Signed s ((joint C.box C.num).eval x)) :
    Signed s (C.Lp.eval x) := by
  apply C.transfer _ (C.inside hx ht) hs
  rw [eval_mul,h,zero_mul]

theorem fγ : C.f < C.γ := C.fd.trans (C.dg.trans (C.gB.trans (C.BY.trans C.Yγ)))
theorem wq₀ : C.w < C.q := C.wj.trans (C.jp.trans (C.pN.trans (C.Nδ.trans C.δq)))
theorem Yw : C.Y < C.w := C.Yγ.trans (C.γL.trans C.Lw)
theorem Bq₀ : C.B < C.q := C.BY.trans (C.Yw.trans C.wq₀)
theorem startv : C.start < C.v := C.start_bounds.2.trans C.ξv
theorem startf : C.start < C.f := C.startv.trans C.vf

theorem signα : Signed true (C.Lp.eval C.α) := by
  apply C.transfer _ (C.front C.αρ) (joint_root C.R.ref false false 0)
  rw [eval_mul,eval_mul,show (C.F false).eval C.α = 0 from
    root_eval C.R.ref.stable false false 0,zero_mul,zero_mul]

theorem signξ : Signed true (C.Lp.eval C.ξ) := by
  rw [C.on_upper (x := C.ξ) (by simp [mid])]
  exact joint_root C.R.ref true true 0

theorem signπ : Signed true (C.Lp.eval C.π) := by
  rw [C.on_upper (x := C.π) (by simp [mid])]
  exact joint_root C.R.ref false true 1

theorem signK : Signed false (C.Lp.eval C.K) := by
  rw [C.on_upper (x := C.K) (by simp [mid])]
  exact joint_root C.R.ref true true 1

theorem signγ : Signed false (C.Lp.eval C.γ) := by
  rw [C.on_upper (x := C.γ) (by simp [mid])]
  exact joint_root C.R.ref false true 2

theorem signN : Signed true (C.Lp.eval C.N) := by
  rw [C.on_upper (x := C.N) (by simp [mid])]
  exact joint_root C.R.ref true true 2

theorem signδ : Signed true (C.Lp.eval C.δ) := by
  rw [C.on_upper (x := C.δ) (by simp [mid])]
  exact joint_root C.R.ref false true 3

theorem signu : Signed false (C.Lp.eval C.u) := by
  have h := C.R.joint_sign C.three.live
  rw [C.three.cell] at h
  exact C.transfer (C.upper_zero C.three (by decide) (by decide))
    (C.inside (C.start_bounds.2.trans (C.ξπ.trans C.πu))
      (C.us.trans (C.sv.trans (C.vf.trans C.fq₀))).le) h

theorem signp : Signed false (C.Lp.eval C.p) := by
  have h := C.R.joint_sign C.seven.live
  rw [C.seven.cell] at h
  exact C.transfer (C.upper_zero C.seven (by decide) (by decide))
    (C.inside (C.startf.trans (C.fγ.trans (C.γL.trans (C.Lw.trans (C.wj.trans C.jp)))))
      (C.pN.trans (C.Nδ.trans C.δq)).le) h

theorem signq : Signed false (C.Lp.eval C.q) := by
  have h := C.R.joint_sign C.sevenH.live
  rw [C.sevenH.cell] at h
  exact C.transfer (C.upper_zero C.sevenH (by decide) (by decide))
    (C.inside (C.startf.trans C.fq₀)
      le_rfl) h

end
end SPR.N9.LongPair.Chart
