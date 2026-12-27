import SPR.N9.PairJet.Fraction

/-!
# Common positive denominator for both signed differences
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone
namespace Stage
variable (P : Stage)

def den (b f : Bool) := (P.arm b f).W * (P.G.v*P.G.V*(P.arm b f).Z)
theorem Wp (b f : Bool) : 0 < (P.arm b f).W :=
  mul_pos (mul_pos P.G.up P.G.Up) (P.arm b f).yp
theorem den_pos (b f : Bool) : 0 < P.den b f :=
  mul_pos (P.Wp b f) (mul_pos (mul_pos P.G.vp P.G.Vp) (P.arm b f).Zp)

theorem common (b f : Bool) {x A B C : ℝ}
    (h : P.G.D * x = A * (1 / ((P.p-P.Y)*(P.q-P.Y)*(P.node b-P.Y))) -
      B * (1 / ((P.p-P.i)*(P.q-P.i)*(P.node b-P.i))))
    (he : A-B = P.G.D*C) :
    P.den b f * x = A*(P.arm b f).S + C*(P.arm b f).W := by
  rw [← P.ue,← P.Ue,← P.ye b f,← P.ve,← P.Ve,← P.Ze b f] at h
  let T := P.G.v*P.G.V*(P.arm b f).Z
  let W := (P.arm b f).W
  have hw : 0 < W := P.Wp b f
  have ht : 0 < T := mul_pos (mul_pos P.G.vp P.G.Vp) (P.arm b f).Zp
  change P.G.D*x = A*(1/W) - B*(1/T) at h
  field_simp at h
  have e : W + P.G.D*(P.arm b f).S = T := P.prod b f
  apply mul_left_cancel₀ P.G.Dp.ne'
  change P.G.D*(W*T*x) = _
  linarith only [h,congrArg (fun y => y*W) he,congrArg (fun y => A*y) e]

theorem ddF (b f : Bool) :
    P.den b f * P.dd b P.fcn = (P.arm b f).A₀ := by
  have h := congrArg (P.dd b) P.partialF
  simp only [Span.dd_sub,Span.dd_add,Span.dd_scalar,Span.dd_const,zero_add,
    P.dd_pole b P.Yp,P.dd_pole b P.ip] at h
  have he : P.G.c*P.G.L-P.G.d*P.G.M = P.G.D*(-(P.G.L+P.G.d)) := by
    rw [P.c,P.Le,P.de,P.Me,P.D]
    ring
  rw [P.common b f h he,neg_mul,← sub_eq_add_neg]
  rfl

theorem ddG (b f : Bool) :
    P.den b f * (-P.dd b P.main) = (P.arm b f).K₀ := by
  have h := congrArg (P.dd b) P.partialG
  simp only [Span.dd_sub,Span.dd_scalar,P.dd_pole b P.Yp,P.dd_pole b P.ip] at h
  have he : P.G.a+P.G.c-(P.G.a+P.G.d) = P.G.D*(-1) := by rw [P.c,P.de,P.D]; ring
  refine (P.common b f (x := -P.dd b P.main) ?_ he).trans ?_
  · rw [mul_neg,h,neg_sub]
  · rw [neg_one_mul,← sub_eq_add_neg]
    rfl

end Stage

end
end SPR.N9.PairJet
