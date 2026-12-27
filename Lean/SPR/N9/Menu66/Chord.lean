import SPR.N9.Menu66.Both

/-!
# A cubic with nonpositive quadratic and cubic coefficients lies above its chord
-/
namespace SPR.N9.Menu66
noncomputable section

open Twin66 Twin66.Gaps Low66 Late66 Middle66 Set
open Cross.Cone (N)
variable {G : Gaps}
variable (S : Model G) (hn : gamma G S.a₀ ≤ 0)

def form (c d e f a : ℝ) := c+d*a-e*a^2-f*a^3

theorem chord {c d e f a l h : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (hl : 0 < l)
    (ha : l ≤ a) (hh : a < h) (h₀ : 0 ≤ form c d e f l) (h₁ : 0 ≤ form c d e f h) :
    0 ≤ form c d e f a := by
  have h₂ := sub_nonneg.mpr ha
  have h₃ := sub_pos.mpr hh
  have hp := hl.trans_le ha
  have hq := hp.trans hh
  have := sub_pos.mpr (ha.trans_lt hh)
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (ha.trans_lt hh))
  have hs : (h-l)*form c d e f a = (h-a)*form c d e f l+(a-l)*form c d e f h+
      (h-l)*(a-l)*(h-a)*(e+f*(a+h+l)) := by unfold form;ring
  rw [hs]
  positivity

def curve (j : Bool) (q o i v Q E a : ℝ) :=
  (1+q)*Neg66.xi₀ q o i v a-Q*(Neg66.K j q o i v a+a*E)

theorem coefficients (j : Bool) {q o i v Q E : ℝ}
    (hq : 0 < q) (ho : 0 < o) (hi : 0 < i) (hv : 0 < v) (hQ : 0 < Q) :
    ∃ c d e f : ℝ, 0 ≤ e ∧ 0 ≤ f ∧ ∀ a, curve j q o i v Q E a = form c d e f a := by
  let t := (r q-r o+v/(1+v))*(1+v)^3
  let u := (o+(1+q*o)*v)*(1+i*v)
  let b := if j then u*(9/(4*(1-o))) else 0
  let w := if j then u*Neg66.phi v else 0
  have hw : 0 ≤ w := by
    have hu : 0 < u := by unfold u; positivity
    unfold w Neg66.phi
    split <;> positivity
  refine ⟨(1+q)*(1-2*i-t*i)-Q*(if j then 0 else 2*q),
    (1+q)*(2*q-1-q*o+t*q)-Q*(q-1+q^2+E+b),
    (1+q)*(4*o^2/9)+Q*(4*o/9+w), Q*(4*o^2/27),by positivity,by positivity,?_⟩
  intro a
  unfold curve form Neg66.xi₀ Neg66.K Neg66.impact Neg66.pi
  cases j <;> simp only [b,w,t,u,if_true,Bool.false_eq_true,if_false] <;> ring

end
end SPR.N9.Menu66
