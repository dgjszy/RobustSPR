import SPR.N9.TrueGain.Product

/-!
# Removing the penultimate location from three constraints

The excess price is divided only by the positive height at j and
the fixed distance between the two weak roots.
-/
namespace SPR.N9.TrueGain
noncomputable section
variable {x y D U H J A T R : ℝ}

def need (H J D : ℝ) := max 0 ((H-J)/(D*J))

theorem cost (hx : 0 < x) (hd : 0 < D) (hp : 0 < H)
    (h : H * (x / (x + D)) < J) : need H J D < 1 / x := by
  have he := add_pos hx hd
  have hj := (mul_pos hp (div_pos hx he)).trans h
  rw [need,max_lt_iff]
  refine ⟨one_div_pos.mpr hx,?_⟩
  rw [div_lt_div_iff₀ (mul_pos hd hj) hx]
  rw [← mul_div_assoc,div_lt_iff₀ he] at h
  linarith only [h]

theorem required (hx : 0 < x) (hu : U < 1 / x)
    (h : R ^ 2 < x * y) : R ^ 2 * U < y := by
  have hh := mul_le_mul_of_nonneg_left hu.le (sq_nonneg R)
  refine hh.trans_lt ?_
  rw [mul_one_div,div_lt_iff₀ hx,mul_comm y]
  exact h

def test (U D A T : ℝ) := 2/(1+U*D)+2/(1+U*A)+1/(1+U*T)

theorem fall (hx : 0 < x) (hu : U < 1 / x) (hn : 0 ≤ U)
    (hd : 0 < D) : x / (x + D) < 1/(1+U*D) := by
  have h := (lt_div_iff₀ hx).mp hu
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right h hd]

theorem pass (hx : 0 < x) (hu : U < 1 / x) (hn : 0 ≤ U)
    (hd : 0 < D) (ha : 0 < A) (ht : 0 < T)
    (h : 1 / x - 2 / (x + D) - 2 / (x + A) < 1 / (x + T)) : 1 < test U D A T := by
  have e := mul_lt_mul_of_pos_left h hx
  rw [mul_sub,mul_sub,mul_one_div,div_self hx.ne'] at e
  have f (a : ℝ) : 2/a = 2*(1/a) := by ring
  have g (a : ℝ) : x/a = x*(1/a) := by ring
  have u := fall hx hu hn hd
  have v := fall hx hu hn ha
  have w := fall hx hu hn ht
  rw [g] at u v w
  unfold test
  simp only [f] at e ⊢
  linarith only [e,u,v,w]

end
end SPR.N9.TrueGain
