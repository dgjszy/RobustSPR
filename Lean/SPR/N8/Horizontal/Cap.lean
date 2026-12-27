import SPR.N8.Horizontal.Net

/-!
# The two left test locations

The scalar x is compactified as x/(1+x), so the remaining price
comparison is a polynomial of degree four on a closed interval.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section


def cap (k h l : ℝ) := (k+h*l)^2/((k+h)*(k+l))

def factor (i : Bool) : ℝ := if i then 9/2 else 4
def loc (i : Bool) (a : ℝ) := if i then 1/(3-2*a) else 1/(2-a)

theorem location {a : ℝ} (ha : a < 1) (i : Bool) :
    0 < loc i a ∧ loc i a < 1 ∧
      factor i * loc i a * ((1 - loc i a) * (1 - a)) = (1 - a * loc i a) ^ 2 := by
  have h₁ : 1 < 2-a := by linarith
  have h₂ : 1 < 3-2*a := by linarith
  have ht := zero_lt_one.trans h₁
  have hu := zero_lt_one.trans h₂
  cases i <;> simp only [loc,factor,Bool.false_eq_true,if_false,if_true]
  all_goals
    refine ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith),?_⟩
    field_simp
    ring

def mix (a b : ℝ) := 1-(1-a)*b

namespace Scale

variable (F : Scale)

def v₀ := F.s/(F.k+F.s)

theorem h_min : F.w ^ 2 < F.h :=
  F.wf'.trans (mul_lt_of_lt_one_left F.hp F.ft)

theorem left_test (i : Bool) (l : ℝ) (e : l = loc i F.a) :
    mix l F.v₀ ^ 3 * mix ((1 - F.loss) * l) F.v₀ <
      factor i * l * (1 - F.η * l) ^ 2 * cap F.k F.h l * (1 - F.v₀) := by
  obtain ⟨hl,ht,he⟩ := location F.at' i
  rw [← e] at hl ht he
  have ht₁ := sub_pos.mpr ht
  have ht₂ := sub_pos.mpr F.at'
  have hk := F.kp
  have hh := F.hp
  have hs := F.sp
  have hn := F.net hl.le ht
  have hh' := sub_nonneg.mpr F.loss_one
  have hx := F.xp
  have hc : (1+(1-F.loss)*(F.x*l))*(1-l)*(1-F.a)*(F.k+l)*(F.k+F.h)*(1+F.x*l)^3 <
      ((1-F.a*l)*(1-F.η*l))^2*(F.k+F.h*l)^2*(1+F.x)^3 := by
    apply lt_of_le_of_lt _ hn
    gcongr
    exact F.hr.le
  rw [mul_pow _ (1-F.η*l),← he] at hc
  have h₁ : mix l F.v₀ = (1+F.x*l)/(1+F.x) := by
    unfold mix v₀ x
    field_simp
    ring
  have h₂ : mix ((1-F.loss)*l) F.v₀ = (1+(1-F.loss)*(F.x*l))/(1+F.x) := by
    unfold mix v₀ x
    field_simp
    ring
  have h₃ : 1-F.v₀ = 1/(1+F.x) := by
    unfold v₀ x
    field_simp
    ring
  rw [h₁,h₂,h₃,cap]
  field_simp
  apply lt_of_mul_lt_mul_left _ (mul_nonneg ht₁.le ht₂.le)
  convert hc using 1 <;> simp only [mul_assoc,mul_comm,mul_left_comm]

end Scale

end
end SPR.N8.Horizontal
