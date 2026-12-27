import SPR.N9.PairJet.Reads

/-!
# A constant or affine weight on the whole interval
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone
namespace Stage
variable (P : Stage)

variable (b f : Bool)
theorem at_node : val (P.linear f) b =
    (P.arm b f).Q + (P.arm b f).rate * (P.G.V - (P.arm b f).Z) := by
  simp only [linear,val_sub,val_const,val_mul,Span.val_shift,P.Ve,P.Ze]
  change (P.arm b f).Q - (P.arm b f).rate * _ = _
  ring

theorem at_low : val (P.linear f) false =
    (P.arm b f).Q + (P.arm b f).rate * (P.G.V - P.G.v) :=
  P.at_node false f

theorem fore_weight : P.fore b (P.linear f) = -(P.arm b f).rate := by
  have hh (A B : Jet) : P.fore b (A-B) = P.fore b A - P.fore b B := by
    cases b <;> simp [Span.fore,Span.line] <;> ring
  rw [linear,hh,P.fore_mul,P.fore_const,P.fore_const,P.fore_shift,val_const]
  change 0 - ((P.arm b f).rate * 1 + 0 * _) = _
  ring

theorem initial : P.Reads b f (P.g₀ f) (P.arm b f).n (P.arm b f).C (P.arm b f).K := by
  have h := P.original b f
  constructor
  · rw [g₀,val_mul,mul_left_comm,h.left,P.at_low b f]
    rfl
  · rw [g₀,mul_comm (P.linear f),P.fore_mul,P.at_node,P.fore_weight,mul_add,← mul_assoc
      (P.scale b f) (P.fore b P.main),h.chord]
    have he : P.scale b f * val P.main false = -P.G.w*(P.arm b f).y*(P.arm b f).Z := by
      rw [← h.left]
      unfold scale
      ring
    rw [← mul_assoc,he]
    change _ = (P.arm b f).Q*(P.arm b f).B + (P.arm b f).rate*
      ((P.G.V-(P.arm b f).Z)*(P.arm b f).B + P.G.w*(P.arm b f).y*(P.arm b f).Z)
    ring
  · rw [g₀,linear,sub_mul,mul_assoc,mul_comm (P.shift P.q),P.dd_sub,
      P.dd_scalar,P.dd_scalar,P.dd_linear,sub_self,mul_zero,add_zero]
    have hs : P.den b f * P.fore b P.main = P.UV*(P.arm b f).B := by
      rw [P.split_den,mul_assoc,← h.chord]
      rfl
    change P.den b f * (-((P.arm b f).Q * _ - (P.arm b f).rate * _)) =
      (P.arm b f).Q*(P.arm b f).K₀ + (P.arm b f).rate*P.G.U*P.G.V*(P.arm b f).B
    rw [← h.cost,mul_assoc (P.arm b f).rate P.G.U P.G.V]
    unfold UV at hs
    linarith only [congrArg (fun z => (P.arm b f).rate*z) hs]

end Stage

end
end SPR.N9.PairJet
