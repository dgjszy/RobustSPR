import SPR.N9.SecPair.Span

/-!
# Newton product rule, including coincident neighboring nodes
-/
namespace SPR.N9.SecPair
noncomputable section

namespace Span
variable (P : Span)

variable (b : Bool) (F G : Jet)

theorem line_mul : P.line (F*G) = val F false * P.line G + P.line F * val G true := by
  unfold line
  rw [val_mul,val_mul]
  ring

theorem fore_mul :
    P.fore b (F*G) = val F false * P.fore b G + P.fore b F * val G b := by
  cases b
  · exact dot_mul F G false
  · exact P.line_mul F G

theorem aft_mul :
    P.aft b (F*G) = val F b * P.aft b G + P.aft b F * val G true := by
  cases b
  · exact P.line_mul F G
  · exact dot_mul F G true

theorem dd_mul : P.dd b (F*G) =
    val F false * P.dd b G + P.fore b F * P.aft b G + P.dd b F * val G true := by
  apply mul_left_cancel₀ P.pos.ne'
  rw [P.second,P.aft_mul,P.fore_mul]
  have h : val F b - val F false + (P.q - P.node b)*P.fore b F =
      P.gap*P.fore b F := by
    cases b
    · simp [gap]
    · simp [fore,P.sec]
  have k : val G true - val G b = (P.q - P.node b)*P.aft b G := by
    cases b
    · exact (P.sec G).symm
    · simp
  linarith only [congrArg (fun x => x*P.aft b G) h,congrArg (fun x => x*P.fore b F) k,
    congrArg (fun x => val F false*x) (P.second b G),
    congrArg (fun x => x*val G true) (P.second b F)]

theorem line_shift (r : ℝ) : P.line (P.shift r) = 1 := by
  unfold line
  simp only [val_shift,high,low,sub_sub_sub_cancel_right]
  exact div_self P.pos.ne'

@[simp] theorem fore_shift (r : ℝ) : P.fore b (P.shift r) = 1 := by
  simp [fore,line_shift]
@[simp] theorem aft_shift (r : ℝ) : P.aft b (P.shift r) = 1 := by
  simp [aft,line_shift]
@[simp] theorem dd_shift (r : ℝ) : P.dd b (P.shift r) = 0 := by
  simp [dd]
theorem dd_linear (r : ℝ) :
    P.dd b (F * P.shift r) = P.fore b F + P.dd b F * (P.q - r) := by
  simp [dd_mul]

theorem dd_alt (r : ℝ) :
    P.dd b (P.shift r * F) = (P.p - r) * P.dd b F + P.aft b F := by
  simp [dd_mul]

end Span

end
end SPR.N9.SecPair
