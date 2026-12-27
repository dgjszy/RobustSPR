import SPR.N9.EndPair.PinnedValues

/-!
# The moved comparison retains both sets of upper and lower root signs
-/
namespace SPR.N9.EndPair.Chart
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View
variable (C : Chart)

theorem lower_point {x : ℝ} {s : Bool} (h : (C.F false*C.H false).eval x = 0)
    (hx : C.start < x) (ht : x ≤ C.q) (hs : Signed s ((C.base).eval x)) :
    Signed s (C.Lp.eval x) := by
  apply C.transfer _ (C.inside hx ht) hs
  rw [eval_mul,h,zero_mul]

theorem wq₀ : C.w < C.q := C.wj.trans (C.jp.trans (C.pN.trans (C.Nδ.trans C.δq)))
theorem Yw : C.Y < C.w := C.Yγ.trans (C.γL.trans C.Lw)
theorem Bq₀ : C.B < C.q := C.BY.trans (C.Yw.trans C.wq₀)
theorem startv : C.start < C.v := C.start_bounds.2.trans C.ξv
theorem startf : C.start < C.f := C.startv.trans C.vf

theorem signα : Signed true (C.Lp.eval C.α) := by
  apply C.transfer _ (C.front C.αρ) (C.band_sign false false 0 (by decide))
  rw [eval_mul,eval_mul,show (C.F false).eval C.α = 0 from
    C.root false false 0 (by decide),zero_mul,zero_mul]

theorem signξ : Signed true (C.Lp.eval C.ξ) := by
  rw [C.on_upper (x := C.ξ) (by simp [mid])]
  exact C.band_sign true true 0 (by decide)

theorem signπ : Signed true (C.Lp.eval C.π) := by
  rw [C.on_upper (x := C.π) (by simp [mid])]
  exact C.band_sign false true 1 (by decide)

theorem signK : Signed false (C.Lp.eval C.K) := by
  rw [C.on_upper (x := C.K) (by simp [mid])]
  exact C.band_sign true true 1 (by decide)

theorem signγ : Signed false (C.Lp.eval C.γ) := by
  rw [C.on_upper (x := C.γ) (by simp [mid])]
  exact C.band_sign false true 2 (by decide)

theorem signN : Signed true (C.Lp.eval C.N) := by
  rw [C.on_upper (x := C.N) (by simp [mid])]
  exact C.band_sign true true 2 (by decide)

theorem signδ : Signed true (C.Lp.eval C.δ) := by
  rw [C.on_upper (x := C.δ) (by simp [mid])]
  exact C.band_sign false true 3 (by decide)

theorem signu : Signed false (C.Lp.eval C.u) := by
  apply C.transfer (C.upper_zero 7 (by decide) (by cases C.late <;> decide)
    (by cases C.late <;> decide)) (C.inside (C.start_bounds.2.trans (C.ξπ.trans C.πu))
      (C.us.trans (C.sv.trans (C.vf.trans (C.fp₀.trans C.pq)))).le)
  have h := C.pin_sign 7 (C.tp _ (by decide))
  cases e : C.late <;> rw [e] at h <;> exact h

theorem signp : Signed false (C.Lp.eval C.p) := by
  apply C.transfer (C.upper_zero 2 (by decide) (by cases C.late <;> decide)
    (by cases C.late <;> decide)) (C.inside (C.startf.trans (C.fγ.trans (C.γL.trans (C.Lw.trans (C.wj.trans C.jp)))))
      (C.pN.trans (C.Nδ.trans C.δq)).le)
  have h := C.pin_sign 2 (C.tp _ (by decide))
  cases e : C.late <;> rw [e] at h <;> exact h

theorem signq : Signed false (C.Lp.eval C.q) := by
  apply C.transfer (C.upper_zero 1 (by decide) (by cases C.late <;> decide)
    (by cases C.late <;> decide)) (C.inside (C.startf.trans (C.fp₀.trans C.pq))
      le_rfl)
  have h := C.pin_sign 1 (C.tp _ (by decide))
  cases e : C.late <;> rw [e] at h <;> exact h

theorem signi : Signed false (C.Lp.eval C.i) := by
  apply C.lower_point _ (C.startv.trans C.vi) (C.iK.trans (C.Kf.trans (C.fp₀.trans C.pq))).le
    (C.band_sign false false 1 (by decide))
  rw [eval_mul,show (C.F false).eval C.i = 0 from
    C.root false false 1 (by decide),zero_mul]

theorem signB : Signed true (C.Lp.eval C.B) := by
  apply C.lower_point _ (C.startf.trans (C.fd.trans (C.dg.trans C.gB))) (C.Bq₀).le
    (C.band_sign true false 1 (by decide))
  rw [eval_mul,show (C.H false).eval C.B = 0 from
    C.root true false 1 (by decide),mul_zero]

theorem signY : Signed true (C.Lp.eval C.Y) := by
  apply C.lower_point _ (C.startf.trans (C.fd.trans (C.dg.trans (C.gB.trans C.BY)))) (C.Yw.trans C.wq₀).le
    (C.band_sign false false 2 (by decide))
  rw [eval_mul,show (C.F false).eval C.Y = 0 from
    C.root false false 2 (by decide),zero_mul]

theorem signL : Signed false (C.Lp.eval C.L) := by
  apply C.lower_point _ (C.startf.trans (C.fγ.trans C.γL)) (C.Lw.trans C.wq₀).le
    (C.band_sign true false 2 (by decide))
  rw [eval_mul,show (C.H false).eval C.L = 0 from
    C.root true false 2 (by decide),mul_zero]

end
end SPR.N9.EndPair.Chart
