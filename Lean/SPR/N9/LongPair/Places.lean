import SPR.N9.LongPair.Read

/-!
# The lower endpoints and both interpolation nodes
-/
namespace SPR.N9.LongPair.Chart
noncomputable section

open Polynomial Bands Ratio Shift
variable (C : Chart)

theorem signv : Signed true (C.Lp.eval C.v) := by
  have h := C.R.joint_sign C.four.live
  rw [C.four.cell] at h
  rw [C.same (Or.inl rfl)]
  exact h

theorem signf : Signed true (C.Lp.eval C.f) := by
  have h := C.R.joint_sign C.fourH.live
  rw [C.fourH.cell] at h
  rw [C.same (Or.inr rfl)]
  exact h

theorem signg : Signed false (C.Lp.eval C.g) := by
  have h := C.R.joint_sign C.five.live
  rw [C.five.cell] at h
  rw [C.kept (C.five.zero _ _ (by decide) (by decide))]
  exact h

theorem signe : Signed false (C.Lp.eval C.e) := by
  have h := C.R.joint_sign C.eight.live
  rw [C.eight.cell] at h
  rw [C.kept (C.eight.zero _ _ (by decide) (by decide))]
  exact h

theorem signi : Signed false (C.Lp.eval C.i) := by
  apply C.lower_point _ (C.startv.trans C.vi) (C.iK.trans (C.Kf.trans C.fq₀)).le
    (joint_root C.R.ref false false 1)
  rw [eval_mul,show (C.F false).eval C.i = 0 from
    root_eval C.R.ref.stable false false 1,zero_mul]

theorem signB : Signed true (C.Lp.eval C.B) := by
  apply C.lower_point _ (C.startf.trans (C.fd.trans (C.dg.trans C.gB))) (C.Bq₀).le
    (joint_root C.R.ref true false 1)
  rw [eval_mul,show (C.H false).eval C.B = 0 from
    root_eval C.R.ref.stable true false 1,mul_zero]

theorem signY : Signed true (C.Lp.eval C.Y) := by
  apply C.lower_point _ (C.startf.trans (C.fd.trans (C.dg.trans (C.gB.trans C.BY)))) (C.Yw.trans C.wq₀).le
    (joint_root C.R.ref false false 2)
  rw [eval_mul,show (C.F false).eval C.Y = 0 from
    root_eval C.R.ref.stable false false 2,zero_mul]

theorem signL : Signed false (C.Lp.eval C.L) := by
  apply C.lower_point _ (C.startf.trans (C.fγ.trans C.γL)) (C.Lw.trans C.wq₀).le
    (joint_root C.R.ref true false 2)
  rw [eval_mul,show (C.H false).eval C.L = 0 from
    root_eval C.R.ref.stable true false 2,mul_zero]

end
end SPR.N9.LongPair.Chart
