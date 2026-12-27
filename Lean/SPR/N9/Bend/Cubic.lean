import SPR.N9.Bend.Rise

/-!
# The fourth contact makes the strict comparison fail on this same cubic
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


theorem peel : ∃ R, Peel L.P R L.a L.b L.w :=
  (L.ok.sheet true false).peel L.ap L.ab L.bW
    (L.left.zero true false (by decide) (by decide))
    (L.right.zero true false (by decide) (by decide))
    (L.fifth.zero true false (by decide) (by decide))

/-- The fourth contact gives a *strict* upper bound, even for an affine
remainder with zero constant coefficient. -/
theorem falling {R : ℝ[X]} (hR : Peel L.P R L.a L.b L.w) (y : Pin L.D 5 true) :
    L.jump R < 0 := by
  have hwy : L.w < y.t := (L.fifth.before true false 2 (by decide) (by decide)).trans
    (y.after true false 2 (by decide) (by decide))
  have hyj : y.t < L.j := y.right 6 (by decide) (by decide)
  have hr := quartet L.ab L.bW hwy
  have hp (i : Fin 4) : 0 < ![L.a,L.b,L.w,y.t] i :=
    L.ap.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 4) : L.P.eval (![L.a,L.b,L.w,y.t] i) = 0 := by
    fin_cases i
    · exact L.left.zero true false (by decide) (by decide)
    · exact L.right.zero true false (by decide) (by decide)
    · exact L.fifth.zero true false (by decide) (by decide)
    exact y.zero true false (by decide) (by decide)
  have h := (saturated (L.ok.sheet true false) hr.injective hp hz L.fp L.fg L.Pf L.Pg).2
  rw [Fin.sum_univ_four] at h
  change growth L.f L.g L.P ≤
    2 * (L.rate L.a + L.rate L.b + L.rate L.w + L.rate y.t) + L.rate 0 at h
  unfold jump
  linarith only [h,hR.rate L.Pf L.Pg,step_right L.fg (L.gw.trans hwy) hyj]

/-- This is the strict comparison that would exclude the four non-palindromic
words. It is not assumed anywhere in the necessary conditions. -/
def exceeds (R : ℝ[X]) : Prop :=
  L.g * (L.j - L.g) ^ 2 * R.eval L.f < L.f * (L.j - L.f) ^ 2 * R.eval L.g

theorem strict_test {R : ℝ[X]} (hR : Peel L.P R L.a L.b L.w) :
    0 < L.jump R ↔ L.exceeds R := by
  have hf := sub_pos.mpr (L.fg.trans L.gj)
  have hg := sub_pos.mpr L.gj
  have hp := hR.pos L.Pf
  have hq := hR.pos L.Pg
  rw [exceeds,← Real.log_lt_log_iff (mul_pos (mul_pos L.gp (pow_pos hg _)) hp)
      (mul_pos (mul_pos L.fp (pow_pos hf _)) hq),
    Real.log_mul (mul_pos L.gp (pow_pos hg 2)).ne' hp.ne',
    Real.log_mul (mul_pos L.fp (pow_pos hf 2)).ne' hq.ne',
    Real.log_mul L.gp.ne' (pow_pos hg 2).ne',Real.log_mul L.fp.ne' (pow_pos hf 2).ne',
    Real.log_pow,Real.log_pow,jump,rate,rate,step,step,sub_zero,sub_zero,
    ← neg_sub L.j,← neg_sub L.j,change_neg]
  simp only [growth,changeLog,Nat.cast_ofNat]
  constructor <;> intro h <;> linarith

end Fan

end
end SPR.N9.Bend

