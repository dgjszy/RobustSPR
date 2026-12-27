import SPR.N9.Relocate.Layout

/-!
# A chord replaces two of the eight factors
-/
namespace SPR.N9.Relocate
noncomputable section


/-- The old quadratic is changed by a multiple of (X-v)(X-y). -/
def Q (η O v y g t : ℝ) := (t-η)*(t-O)-g*((t-v)*(t-y))

structure Cut (η O v y t : ℝ) where
  g : ℝ
  gp : 0 < g
  start : 0 < Q η O v y g 0
  hit : Q η O v y g t = 0

namespace Cut
variable {η O v y t : ℝ} (D : Cut η O v y t)

def line (x : ℝ) := η+O-D.g*(v+y)-(1-D.g)*(x+t)

theorem factor (x : ℝ) : Q η O v y D.g x = (t-x)*D.line x := by
  unfold Q line
  have he := D.hit
  unfold Q at he
  linarith only [he]

theorem value (ht : 0 < t) (tv : t < v) (vy : v < y) (yo : y < O)
    {x : ℝ} (hx : 0 ≤ x) (xo : x < O) : 0 < D.line x := by
  have h₀ : 0 < D.line 0 := by
    have h := D.start
    rw [D.factor,sub_zero] at h
    exact pos_of_mul_pos_right h ht.le
  have h₁ : 0 < D.line O := by
    have h : Q η O v y D.g O < 0 := by
      rw [Q,sub_self,mul_zero,zero_sub]
      exact neg_neg_of_pos (mul_pos D.gp (mul_pos (sub_pos.mpr (vy.trans yo)) (sub_pos.mpr yo)))
    rw [D.factor] at h
    exact pos_of_mul_neg_right h (sub_nonpos.mpr ((tv.trans vy).trans yo).le)
  have he : O*D.line x = (O-x)*D.line 0+x*D.line O := by unfold line; ring
  exact pos_of_mul_pos_right (he.trans_gt (add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr xo) h₀) (mul_nonneg hx h₁.le))) (hx.trans xo.le)

end Cut

namespace Layout

variable (C : Layout)
def cut {t : ℝ} (hη : t < C.η) (h : C.fits t) :
    Cut C.η C.O C.v C.y t := by
  have hv := hη.trans C.ηv
  have hy := hv.trans C.vy
  have hp := mul_pos (sub_pos.mpr hv) (sub_pos.mpr hy)
  let g := (C.η-t)*(C.O-t)/((C.v-t)*(C.y-t))
  have he : g*((C.v-t)*(C.y-t)) = (C.η-t)*(C.O-t) := div_mul_cancel₀ _ hp.ne'
  refine ⟨g,div_pos (mul_pos (sub_pos.mpr hη) (sub_pos.mpr (hy.trans C.yO))) hp,?_,?_⟩
  · rw [Q]
    apply lt_of_mul_lt_mul_right _ hp.le
    unfold fits at h
    linarith only [h,congrArg (fun w => w*C.v*C.y) he]
  · unfold Q
    linarith only [he]

end Layout

end
end SPR.N9.Relocate
