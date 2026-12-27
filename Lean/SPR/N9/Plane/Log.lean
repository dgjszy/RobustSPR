import SPR.N9.Plane.Link

/-!
# Read both changes as finite inequalities in the reversed distances
-/
namespace SPR.N9.Plane
noncomputable section

open RatioCost Twin
namespace Link
variable (U : Link)

def f (x : ℝ) := (x + U.P.δ) / (x + U.P.β) * ((U.P.D - x) / (1 - x))
def g (x : ℝ) := U.f x * ((U.P.C - x) / (U.P.σ - x))
def j (x : ℝ) := U.f x * (x ^ 4 / ((U.P.σ - x) * (x - U.P.H))) *
  ((U.P.D - x) / (1 - x))

def lf (x : ℝ) := (Real.log (x - -U.P.δ) - Real.log (x - -U.P.β)) +
  (Real.log (x - U.P.D) - Real.log (x - 1))
def lg (x : ℝ) := U.lf x + (Real.log (x - U.P.C) - Real.log (x - U.P.σ))
def lj (x : ℝ) := U.lf x + (4 * Real.log x - (Real.log (x - U.P.σ) +
  Real.log (x - U.P.H))) + (Real.log (x - U.P.D) - Real.log (x - 1))

theorem log_rev (x y : ℝ) : Real.log (x - y) = Real.log (y - x) := by
  rw [← neg_sub y x,Real.log_neg_eq_log]

theorem logs {x : ℝ} (hh : U.P.H < x) (hd : x < U.P.D) :
    0 < U.g x ∧ 0 < U.j x ∧ Real.log (U.g x) = U.lg x ∧ Real.log (U.j x) = U.lj x := by
  have hp := U.P.hp.trans hh
  have ht := hd.trans U.P.d1
  have h₁ := add_pos hp U.P.dp
  have h₂ := add_pos hp (U.P.dp.trans U.P.db)
  have h₃ := sub_pos.mpr hd
  have h₄ := sub_pos.mpr ht
  have h₅ := sub_pos.mpr (ht.trans U.P.s1)
  have h₆ := sub_pos.mpr (ht.trans U.P.c1)
  have h₇ := sub_pos.mpr hh
  have hw := div_pos h₃ h₄
  have hr := div_pos h₁ h₂
  have hv := div_pos h₆ h₅
  have hf : 0 < U.f x := mul_pos hr hw
  have hy := pow_pos hp 4
  have hu := mul_pos h₅ h₇
  have hj := div_pos hy hu
  have he : Real.log (U.f x) = U.lf x := by
    rw [f,lf,Real.log_mul hr.ne' hw.ne',Real.log_div h₁.ne' h₂.ne',
      Real.log_div h₃.ne' h₄.ne',sub_neg_eq_add,sub_neg_eq_add,log_rev x U.P.D,log_rev x 1]
  refine ⟨mul_pos hf hv,mul_pos (mul_pos hf hj) hw,?_,?_⟩
  · rw [g,lg,Real.log_mul hf.ne' hv.ne',Real.log_div h₆.ne' h₅.ne',he,
      log_rev x U.P.C,log_rev x U.P.σ]
  rw [j,lj,Real.log_mul (mul_pos hf hj).ne' hw.ne',Real.log_mul hf.ne' hj.ne',
    Real.log_div hy.ne' hu.ne',Real.log_mul h₅.ne' h₇.ne',Real.log_pow,Nat.cast_ofNat,
    Real.log_div h₃.ne' h₄.ne',he,log_rev x U.P.σ,log_rev x U.P.D,log_rev x 1]

theorem rise : U.g U.S.x < U.g U.S.y ∧ U.j U.S.x < U.j U.S.y := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := U.logs U.joint.left (U.S.xy.trans U.joint.right)
  obtain ⟨h₅,h₆,h₇,h₈⟩ := U.logs (U.joint.left.trans U.S.xy) U.joint.right
  rw [← Real.log_lt_log_iff h₁ h₅,← Real.log_lt_log_iff h₂ h₆,h₃,h₄,h₇,h₈]
  have ha := U.joint.first
  have hb := U.joint.last
  simp only [firstForm,lastForm,Twin.Segment.change,sub_zero,lg,lj,lf] at ha hb ⊢
  constructor <;> linarith only [ha,hb]

end Link

end
end SPR.N9.Plane
