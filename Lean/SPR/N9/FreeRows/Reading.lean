import SPR.N9.FreeRows.Six

/-!
# One function for the five late contacts in every choice of origin
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

abbrev Ω := V.e * V.O

def baseGain := V.h * V.Y * V.Ω * V.l / (V.d * V.j * V.N)

def U (t : ℝ) := (t - V.r) * (t - V.s) / ((t - V.c) * (t - V.ξ))
def χ (t : ℝ) := V.baseGain * V.U t * (t - V.α) / (V.G * (t + V.τ))
def J (t : ℝ) := V.baseGain * (V.d - t) * (V.j - t) / ((V.h - t) * (V.l - t))
def angle (t : ℝ) := (t - V.ρ) * (t - V.π) / ((t - V.α) * (t - V.A))
def M (t : ℝ) := (V.Y - V.N / V.Ω * V.J t) / t

def late (b : Bool) (t : ℝ) :=
  if b then (t - V.k) * (t - V.n) else (t - V.A) * (t - V.N)
def face (f : Bool) (t : ℝ) :=
  if f then V.angle t * (t - V.A) * (t - V.γ) * (t - V.δ) else V.e * (t - V.i) * (t - V.Y) * (t - V.O)
def toll (b : Bool) (t : ℝ) := if b then V.odd t else 1

theorem Ωp : 0 < V.Ω := mul_pos V.ep V.Op
theorem base_pos : 0 < V.baseGain :=
  div_pos (mul_pos (mul_pos (mul_pos V.hp V.Yp) V.Ωp) V.lp)
    (mul_pos (mul_pos V.dp V.jpos) V.Np)

theorem odd_balance (b : Bool) {t : ℝ} (ht : V.ξ < t) :
    V.toll b t * (V.gain b * V.other b t) =
      V.G * ((t + V.τ) * (t - V.ξ)) * V.late b t := by
  cases b
  · simp only [late,other,toll,Bool.false_eq_true,if_false,one_mul,G]
    ring
  · have hη := sub_pos.mpr (V.ηξ.trans ht)
    have hω := sub_pos.mpr (V.ωα.trans (V.αr.trans
      (V.rρ.trans (V.ρη.trans (V.ηξ.trans ht)))))
    simp only [late,other,toll,if_true,odd,← V.actual_ratio]
    change _ * (V.g * _) = _
    field_simp

theorem even_balance (f : Bool) {t : ℝ} (ht : V.α < t) (ha : t ≠ V.A) :
    V.weight f * V.even f t = (t - V.α) * V.face f t := by
  cases f
  · simp only [even,face,e,Bool.false_eq_true,if_false]
    ring
  · have hp := sub_pos.mpr ht
    have hk := sub_ne_zero.mpr ha
    simp only [even,face,V.unit_weight,if_true,angle]
    field_simp


end SPR.N9.FreeRate.View
end
