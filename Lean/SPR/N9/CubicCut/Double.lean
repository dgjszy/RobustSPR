import SPR.N9.CubicCut.Face

/-!
# Remove the two nested square roots in the outer test
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 CubicCut
variable {D : Frame} (F : D.Fifth)

theorem two_squares {w a b l : ℝ} (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    w*(l+2*Real.sqrt (Real.sqrt 3/2*a*b*l)) < 1 ↔
      w*l < 1 ∧ 12*w^4*(a*b*l)^2 < (1-w*l)^4 := by
  have he : 0 < Real.sqrt 3/2*a*b*l := by positivity
  let u := w*(2*Real.sqrt (Real.sqrt 3/2*a*b*l))
  have hu : 0 < u := by unfold u; positivity
  have hs : u^4 = 12*w^4*(a*b*l)^2 := by
    have hq : u^2 = 2*w^2*Real.sqrt 3*(a*b*l) := by
      unfold u
      rw [mul_pow,mul_pow,Real.sq_sqrt he.le]
      ring
    rw [show u^4=(u^2)^2 by ring,hq,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  rw [mul_add,← lt_sub_iff_add_lt',← hs]
  change u < _ ↔ _
  constructor
  · intro h
    exact ⟨sub_pos.mp (hu.trans h),pow_lt_pow_left₀ h hu.le (by decide)⟩
  rintro ⟨h,h₄⟩
  by_contra! hn
  exact h₄.not_ge (pow_le_pow_left₀ (sub_pos.mpr h).le hn 4)

def outerSigns :=
  let a := F.outerAmp
  let b := (F.u-D.i)/(D.i-D.τ)
  let l := outerPrice (D := D)
  D.window*l < 1 ∧ 12*D.window^4*(a*b*l)^2 < (1-D.window*l)^4

theorem outer_iff (h : D.FirstPart) (hs : D.s < F.u) (hx : F.ξ < D.s) :
    D.window*F.innerTest < 1 ↔ F.outerSigns :=
  two_squares D.window_pos (F.outer_lower hs hx).1
    (div_pos (sub_pos.mpr F.iu) (sub_pos.mpr D.τi))
    (outer_cost h (lt_add_of_pos_right D.γ zero_lt_one)).1

end
end SPR.N9.Twelve.Frame.Fifth
