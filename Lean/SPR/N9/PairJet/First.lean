import SPR.N9.PairJet.Base

/-!
# The first divided difference before multiplication by the remote factor
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone
namespace Stage
variable (P : Stage)

variable (b f : Bool)

theorem read_p : val P.main false = -P.G.w/(P.G.u*P.G.v) := by
  simp only [main,val_mul,val_inv,Span.val_shift,Span.low,P.w,P.ue,P.ve]
  rw [neg_sub]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem first :
    P.G.u*(P.arm b f).y*P.G.v*(P.arm b f).Z * P.fore b P.main = (P.arm b f).B := by
  have hg := P.fore_drop b (P.shift P.N*(P.shift P.Y)⁻¹) P.ip
  have hh := P.fore_drop b (P.shift P.N) P.Yp
  change P.fore b P.main * _ = _ - val P.main false at hg
  rw [P.read_p,← P.Ze b f] at hg
  rw [P.fore_shift,val_mul,val_inv,P.val_shift,P.val_shift,Span.low,← P.ye b f,
    ← P.ue,show P.p-P.N = -P.G.w by rw [P.w,neg_sub]] at hh
  have hu := P.G.up
  have hv := P.G.vp
  have ha : P.G.a+P.G.c = P.G.u+P.G.w := by rw [P.ue,P.w,P.ae,P.c]; ring
  field_simp at hg hh
  change _ = (P.G.a+P.G.c)*P.G.v + P.G.w*(P.arm b f).y
  rw [ha]
  linarith only [congrArg (fun x => x*(P.arm b f).y) hg,congrArg (fun x => P.G.v*x) hh]

def UV := P.G.U*P.G.V

theorem split_den : P.den b f = P.UV * (P.G.u*(P.arm b f).y*P.G.v*(P.arm b f).Z) := by
  change (P.G.u*P.G.U*(P.arm b f).y)*(P.G.v*P.G.V*(P.arm b f).Z) = _
  unfold UV
  ring

end Stage

end
end SPR.N9.PairJet
