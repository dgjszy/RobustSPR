import SPR.N9.FifthGain.Moving

/-!
# The actual upper-even, upper-odd contact before the weak root s

Retain the very same common factor that decreases from this row to
the fifth. The extra factors in the two angles are evaluated separately.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)
def bill (t : ℝ) := t * (t - c M) * (t - e M) * (p M - t)
def paid (t : ℝ) := (t - r M) * (s M - t) * (t - R M) * (t - P M)
def rest (t : ℝ) := (g M - t) * (d M - t) * (w M 6 - t) * (w M 8 - t)

theorem u_pos : 0 < u M := tp M 2 (by decide)
theorem uK : u M < K M := (uz M).trans (E M).ik
theorem ul : u M < l M := (uz M).trans (zl M)
theorem up : u M < p M := (uz M).trans (ig M)
theorem cu : c M < u M := (cP M).trans (Pu M)
theorem eu : e M < u M := (eP M).trans (Pu M)

theorem bill_pos : 0 < bill M (u M) :=
  mul_pos (mul_pos (mul_pos (u_pos M) (sub_pos.mpr (cu M))) (sub_pos.mpr (eu M)))
    (sub_pos.mpr (up M))

theorem paid_pos : 0 < paid M (u M) :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr ((rc M).trans (cu M))) (sub_pos.mpr (us M)))
    (sub_pos.mpr (Ru M))) (sub_pos.mpr (Pu M))

theorem cancel_fee :
    commonFee M (u M) * (pe M * (E M).κ * (N M - u M) * (w M 7 - u M)) =
      po M * rest M (u M) := by
  have hp : 0 < pe M := M.lead false
  have hk := (E M).κp
  have h₁ := sub_pos.mpr ((uK M).trans (kn M))
  have h₂ := sub_pos.mpr (lt₇ M (uz M))
  rw [commonFee,scale,rest,g,d]
  field_simp

theorem cancel_row :
    pe M * paid M (u M) * (h M - u M) * (E M).μ * (γ M - u M) *
      (δ M - u M) * (w M 7 - u M) =
    po M * bill M (u M) * (l M - u M) * rest M (u M) := by
  have he := Middle.equal M (show (M.D.Q true true).eval (u M) = 0 from M.contact 2)
  rw [Middle.right,edge_eval] at he
  change pe M * ((u M - r M) * (s M - u M) * (h M - u M) *
    ((E M).μ * ((u M - R M) * (u M - P M) * (u M - γ M) * (u M - δ M)))) * _ = _ at he
  rw [← neg_sub (γ M),← neg_sub (δ M)] at he
  simpa only [Middle.left,Middle.common,bill,paid,rest,r,s,c,h,l,e,p,g,d,mul_neg,
    neg_mul,neg_neg,mul_assoc,mul_comm,mul_left_comm] using he

theorem third_value :
    commonFee M (u M) * bill M (u M) = paid M (u M) * ψ M (u M) * V M (u M) := by
  have hp : 0 < pe M := M.lead false
  have hh := sub_pos.mpr (lt₇ M (uz M))
  have hk := sub_pos.mpr (uK M)
  have hn := sub_pos.mpr ((uK M).trans (kn M))
  have hl := sub_pos.mpr (ul M)
  have hκ := (E M).κp
  have he := congrArg (fun x : ℝ => x * bill M (u M) * (l M - u M)) (cancel_fee M)
  dsimp only at he
  have hs : commonFee M (u M) * (pe M * (E M).κ * (N M - u M) * (w M 7 - u M)) *
      bill M (u M) * (l M - u M) =
    pe M * paid M (u M) * (h M - u M) * (E M).μ * (γ M - u M) *
      (δ M - u M) * (w M 7 - u M) := by
    rw [he,cancel_row]
    ac_rfl
  rw [ψ,V,← mul_div_assoc (paid M (u M)),div_mul_div_comm,
    eq_div_iff (mul_pos hl (mul_pos (mul_pos hκ hk) hn)).ne']
  apply mul_right_cancel₀ (mul_pos hp hh).ne'
  have hmove := congrArg (fun x : ℝ => x * (K M - u M)) hs
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hmove

end SPR.N9.FifthGain
end
