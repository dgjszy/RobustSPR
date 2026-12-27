import SPR.N9.Crest.Lift

/-!
# The sign of the angular determinant at the common affine intercept
-/
namespace SPR.N9.Crest
noncomputable section

namespace Source
variable (P : Source)

def lowZ (t : Bool) := P.Z t / (P.den t * P.F t)
def lowC (t : Bool) := P.C t / P.F t

theorem triangle_eq :
    triangle P.p P.q P.b =
      2 * (P.Z false + P.b * P.den false * P.F false) * P.C false +
        P.F false * (2 * P.Z false + P.b * P.den false * P.F false) -
        P.den false * P.C false * P.F false := by
  simp only [triangle,C,Z,F,K,J,I,A,V,den,num,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat,
    Bool.false_eq_true,↓reduceIte]

theorem low_triangle (hb : P.b ≤ 1 / 2) :
    P.lowC false - P.lowZ false ≤
      2 * (P.lowZ false + P.b) * (P.lowC false + 1 / 2) := by
  have h := third P.pp P.pq hb P.root
  rw [P.triangle_eq] at h
  have := P.dp false
  have := P.Fp false
  unfold lowZ lowC
  field_simp
  linarith only [h]

variable (t : Bool)

theorem intercept_z :
    P.Z t + P.num t * P.F t = P.A t * P.K t := by
  rw [P.eq_Z]
  unfold F A
  ring

theorem intercept_c :
    (P.lowC t - P.p) * (P.q + P.L t) =
      (P.q - P.p) * (P.lowZ t + P.L t) := by
  have hd := P.dp t
  have hf := P.Fp t
  rw [lowC,lowZ]
  field_simp
  have he := P.intercept_z t
  rw [show P.num t = P.L t * P.den t from (P.L_eq t).symm] at he
  unfold K at he
  rw [← P.eq_V t] at he
  unfold C
  have he' := congrArg (fun x => x * (P.q - P.p)) he
  dsimp only at he'
  linarith only [he']

end Source
end
end SPR.N9.Crest
