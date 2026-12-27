import SPR.N9.PairJet.Lengths

/-!
# Partial fractions before taking differences
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone
namespace Stage
variable (P : Stage)

private theorem clear {A B C D X Y : Jet}
    (hx : ∀ i, val X i ≠ 0) (hy : ∀ i, val Y i ≠ 0)
    (he : A = D*X*Y + B*Y - C*X) :
    A*X⁻¹*Y⁻¹ = D + B*X⁻¹ - C*Y⁻¹ := by
  apply remove (D := Y) hy
  apply remove (D := X) hx
  calc
    _ = A*(X*X⁻¹)*(Y*Y⁻¹) := by ring
    _ = D*X*Y + B*Y*(X*X⁻¹) - C*X*(Y*Y⁻¹) := by
      rw [cancel hx,cancel hy,mul_one,mul_one,mul_one,mul_one,he]
    _ = _ := by ring

theorem partialF :
    const P.G.D * P.fcn = const P.G.D + const (P.G.c*P.G.L)*(P.shift P.Y)⁻¹ -
      const (P.G.d*P.G.M)*(P.shift P.i)⁻¹ := by
  unfold fcn
  rw [← mul_assoc,← mul_assoc]
  apply clear (fun i => (P.away P.Yp i).ne') (fun i => (P.away P.ip i).ne')
  simp only [P.c,P.D,P.Le,P.de,P.Me,const_mul,const_sub,Span.shift]
  ring

theorem partialG :
    const P.G.D * P.main = const (P.G.a+P.G.d)*(P.shift P.i)⁻¹ -
      const (P.G.a+P.G.c)*(P.shift P.Y)⁻¹ := by
  unfold main
  rw [← mul_assoc,← mul_assoc,mul_right_comm,← zero_add (const (P.G.a+P.G.d) * _)]
  apply clear (fun i => (P.away P.ip i).ne') (fun i => (P.away P.Yp i).ne')
  simp only [P.c,P.D,P.ae,P.de,const_add,const_sub,Span.shift]
  ring

end Stage

end
end SPR.N9.PairJet
