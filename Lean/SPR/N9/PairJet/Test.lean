import SPR.N9.PairJet.Budget

/-!
# Adding back the full quartic remainder
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone
namespace Stage
variable (P : Stage)

def kernel (L : Rates) := const L.a * P.main + const L.b * P.extra + const L.c * P.last +
    ((P.shift P.i)⁻¹ * (const L.e + const L.f * P.X)) * P.shift P.N

def test (L : Rates) (A k : ℝ) (B J : Jet) :=
  B*P.fcn + J*(P.tilt A k*P.kernel L)

theorem lowerX (h : 0 < P.p) : Down P.X⁻¹ := by
  simpa only [Span.shift,const_zero,sub_zero] using P.pole h

theorem lowerJ {J : Jet} (hp : 0 < P.p) (hj : Down (P.X*J)) : Down J := by
  have he : P.X*P.X⁻¹ = 1 := by
    simpa only [Span.shift,const_zero,sub_zero] using P.inverse hp
  have h := hj.mul (P.lowerX hp)
  rwa [mul_right_comm,he,one_mul] at h

theorem admissible (L : Rates) (b : Bool) {A k : ℝ} (h : P.Remote A k)
    {B J : Jet} (hp : 0 < P.p) (hf : Down B) (hj : Down (P.X*J))
    (price : val B b ≤ val J b * (A*(P.G.a/P.G.d)*P.bill L b)) :
    P.dd b (P.test L A k B J) ≤ 0 := by
  have hj' := P.lowerJ hp hj
  have hm := P.paid L b h hf hj' price
  let R := P.tilt A k * (P.shift P.i)⁻¹
  have hr : Down R := h.down.mul (P.pole P.ip)
  have he (F : Jet) (hd : Down F) : P.dd b ((F*R)*P.shift P.N) ≤ 0 := by
    simpa using (hd.mul hr).bound P.toSpan b P.N_sign
  have eq : P.test L A k B J =
      B*P.fcn + const L.a*(J*(P.tilt A k*P.main)) +
      const L.b*(J*(P.tilt A k*P.extra)) + const L.c*(J*(P.tilt A k*P.last)) +
      const L.e*((J*R)*P.shift P.N) + const L.f*((P.X*J*R)*P.shift P.N) := by
    unfold test kernel R
    ring
  rw [eq]
  simp only [Span.dd_add,Span.dd_scalar]
  exact add_nonpos (add_nonpos hm (mul_nonpos_of_nonneg_of_nonpos L.he (he J hj')))
    (mul_nonpos_of_nonneg_of_nonpos L.hf (he _ hj))

end Stage

end
end SPR.N9.PairJet
