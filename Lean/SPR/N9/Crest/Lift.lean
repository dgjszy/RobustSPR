import SPR.N9.Crest.Allowance
import SPR.N9.Crest.Read

/-!
# Homogeneous coordinates for the common lower intercept
-/
namespace SPR.N9.Crest
noncomputable section

namespace Source
variable (P : Source)

def I := (1 + P.q)^2
def J := 1 + 2 * P.q + P.p * P.q
def G := P.J / P.I
def den (t : Bool) := (1 + 2 * P.q) * (if t then 2 else 1 + P.b)
def num (t : Bool) := P.b * P.den t + (if t then P.q else 2 * P.b * P.q)
def A (t : Bool) := P.p * P.den t + P.num t
def V (t : Bool) := P.q * P.den t + P.num t
def K (t : Bool) := P.J * (P.p + P.b) * P.V t
def F (t : Bool) := P.K t + P.p * P.I * P.A t
def Z (t : Bool) := P.p * budget t P.p P.q P.b
def C (t : Bool) := P.p * P.F t + (P.q - P.p) * P.J * (P.p + P.b) * P.A t

theorem Ip : 0 < P.I := pow_pos (add_pos one_pos P.qp) 2
theorem Jp : 0 < P.J := by have := P.qp; have := P.pp; unfold J; positivity
theorem Gp : 0 < P.G := div_pos P.Jp P.Ip

variable (t : Bool)
theorem dp : 0 < P.den t := by
  have := P.qp
  have := P.bp
  cases t <;> simp only [den,Bool.false_eq_true,↓reduceIte] <;> positivity
theorem np : 0 < P.num t := by
  have := P.bp
  have := P.qp
  exact add_pos (mul_pos P.bp (P.dp t)) (by split <;> positivity)
theorem Ap : 0 < P.A t := add_pos (mul_pos P.pp (P.dp t)) (P.np t)
theorem Vp : 0 < P.V t := add_pos (mul_pos P.qp (P.dp t)) (P.np t)
theorem Kp : 0 < P.K t := mul_pos (mul_pos P.Jp (add_pos P.pp P.bp)) (P.Vp t)
theorem Fp : 0 < P.F t := add_pos (P.Kp t) (mul_pos (mul_pos P.pp P.Ip) (P.Ap t))

theorem L_eq : P.L t * P.den t = P.num t := by
  have := P.qp
  have := P.bp
  cases t <;> simp only [L,cap,num,den,Bool.false_eq_true,↓reduceIte] <;> field_simp <;> ring

theorem eq_A : (P.p + P.L t) * P.den t = P.A t := by rw [add_mul,P.L_eq,A]
theorem eq_V : (P.q + P.L t) * P.den t = P.V t := by rw [add_mul,P.L_eq,V]
theorem eq_Z :
    P.Z t = P.p * (P.den t * P.K t - P.I * P.A t * P.num t) := by
  cases t <;> simp only [Z,budget,K,J,I,A,V,num,den,Cross.Cone.N,Nat.cast_one,
    Nat.cast_ofNat,Bool.false_eq_true,↓reduceIte] <;> ring

end Source
end
end SPR.N9.Crest
