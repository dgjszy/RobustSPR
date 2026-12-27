import SPR.General.Recovery.Classify

/-!
# The sampled sets are precisely the tests on actual degree n numerators
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox n} {t : ℝ}

/-- At any one positive squared frequency, any two real test components
are realized by a monic degree n numerator. -/
theorem probe (hn : 2 ≤ n) (ht : 0 < t) (x y : ℝ) :
    ∃ b : ℝ[X], b.natDegree = n ∧ (evenAxis b).eval t = x ∧
      t * (oddAxis b).eval t = y := by
  let u := x - (evenAxis (X^n)).eval t
  let v := y / t - (oddAxis (X^n)).eval t
  let f := C u + C v * X
  let b := X^n + f
  have hd : f.natDegree ≤ 1 := by unfold f; compute_degree
  have he : b.natDegree = n := by
    rw [show b = X^n + f from rfl,natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    omega
  let w := Real.sqrt t
  have hw : w^2 = t := Real.sq_sqrt ht.le
  have hz : Segment.value b (Complex.I * (w : ℂ)) =
      Segment.value (X^n) (Complex.I * (w : ℂ)) + ((u : ℂ) + (v : ℂ) * (Complex.I * (w : ℂ))) := by
    simp [Segment.value,b,f,eval₂_add,eval₂_mul]
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,value_evenAxis,value_oddAxis,hw,
    zero_mul,mul_zero,add_zero,zero_add,sub_zero,one_mul] at hr hi
  refine ⟨b,he,?_,?_⟩
  · rw [hr]
    unfold u
    ring
  have h₀ : w ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h₁ : (oddAxis b).eval t = y / t := by
    apply mul_left_cancel₀ h₀
    unfold v at hi
    linear_combination hi
  rw [h₁,mul_div_cancel₀ _ ht.ne']

/-- The local set uses all actual degree n candidates. There is no
exchange between a single simultaneous solution and local tests. -/
def LocalTest (K : RawBox n) (b : ℝ[X]) (t : ℝ) : Prop :=
  ∀ a, K.Contains a → 0 < ratioRe a b (Real.sqrt t)

theorem local_iff (hs : K.Stable) (ht : 0 < t) (b : ℝ[X]) :
    LocalTest K b t ↔ Accept K t ((evenAxis b).eval t) (t * (oddAxis b).eval t) := by
  unfold LocalTest Accept
  refine forall_congr' fun a ↦ forall_congr' fun ha ↦ ?_
  have hp : 0 < Complex.normSq (Segment.value a (Complex.I * (Real.sqrt t : ℂ))) :=
    Complex.normSq_pos.mpr (Segment.value_ne_zero (hs a ha) (by simp))
  change 0 < (Segment.value b _ / Segment.value a _).re ↔ _
  rw [Segment.real_ratio,div_pos_iff_of_pos_right hp,pairing_axes,Real.sq_sqrt ht.le]

theorem same_iff (hn : 2 ≤ n) (hs : K.Stable) (hj : J.Stable) (ht : 0 < t) :
    Same K J t ↔ ∀ b : ℝ[X], b.natDegree = n → (LocalTest K b t ↔ LocalTest J b t) := by
  constructor
  · intro h b _
    rw [local_iff hs ht,local_iff hj ht]
    exact h _ _
  intro h x y
  obtain ⟨b,hd,rfl,rfl⟩ := probe hn ht x y
  rw [← local_iff hs ht,← local_iff hj ht]
  exact h b hd

end
end SPR.General.Recovery
