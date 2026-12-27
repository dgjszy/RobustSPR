import SPR.N9.PinCone.Strict
import Mathlib.Algebra.Polynomial.Div

/-!
# Removing one interpolation node, including a repeated one

Subtract the old value and divide by the monic linear factor. In the
last step the new constant is exactly the top coefficient plus the last
Newton difference. Continuity recovers the identity at the node itself.
-/
namespace SPR.N9.PinCone
noncomputable section
open Set Polynomial Filter Topology

variable {s p h z : ℝ} {f g : ℝ → ℝ} {P : ℝ[X]}

theorem remove_step {u : ℝ → ℝ} {n : ℕ} (hd : P.natDegree ≤ n + 1)
    (eu : Step s p z f u) (hu : ContinuousOn u (Ioo s p))
    (hg : ContinuousOn g (Ioo s p)) (hz : z ∈ Ioo s p)
    (he : ∀ t ∈ Ioo s p, P.eval t = (h - t) * f t + (t - z) * g t) :
    ∃ Q : ℝ[X],
      Q.natDegree ≤ n ∧ Q.coeff n = P.coeff (n+1)+(C (f z) : ℝ[X]).coeff n ∧
      ∀ t ∈ Ioo s p, Q.eval t = (h-t)*u t+g t := by
  let A := P /ₘ (X-C z)
  have hd' : A.natDegree ≤ n := by
    unfold A
    rw [natDegree_divByMonic _ (monic_X_sub_C z),natDegree_X_sub_C]
    omega
  refine ⟨A+C (f z),natDegree_add_le_of_degree_le hd' (by simp),?_,?_⟩
  · have hn : A.coeff (n+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add]
    congr 1
    exact (coeff_divByMonic_X_sub_C_rec P z n).trans (by change _ + z*A.coeff _ = _; rw [hn]; ring)
  have hb := he z hz
  rw [sub_self,zero_mul,add_zero] at hb
  have ex (t : ℝ) (ht : t ∈ Ioo s p) (hne : t ≠ z) :
      (A+C (f z)).eval t = (h-t)*u t+g t := by
    have eq := congrArg (eval t) (P.modByMonic_add_div (X-C z))
    rw [modByMonic_X_sub_C_eq_C_eval,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_C,
      hb,he t ht,eu t ht] at eq
    rw [eval_add,eval_C]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    unfold A
    linear_combination eq
  intro t ht
  by_cases hn : t = z
  · subst t
    have hr : ContinuousOn (fun t => (h-t)*u t+g t) (Ioo s p) :=
      ((continuousOn_const.sub continuousOn_id).mul hu).add hg
    apply tendsto_nhds_unique_of_eventuallyEq
      ((A+C (f z)).continuous.continuousWithinAt (x := z) (s := Ioi z))
      ((hr.continuousAt (isOpen_Ioo.mem_nhds hz)).continuousWithinAt)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hz)]
      with t ht hi
    exact ex t hi (show z < t from ht).ne'
  exact ex t ht hn

theorem remove {n : ℕ} (hd : P.natDegree ≤ n + 1)
    (hf : Strong s p f) (hg : ContinuousOn g (Ioo s p)) (hz : z ∈ Ioo s p)
    (he : ∀ t ∈ Ioo s p, P.eval t = (h - t) * f t + (t - z) * g t) :
    ∃ (Q : ℝ[X]) (u : ℝ → ℝ),
      Q.natDegree ≤ n ∧ Q.coeff n = P.coeff (n+1)+(C (f z) : ℝ[X]).coeff n ∧
      Strong s p u ∧ ∀ t ∈ Ioo s p, Q.eval t = (h-t)*u t+g t := by
  obtain ⟨u,hu,eu⟩ := hf.step hz
  obtain ⟨Q,hq,c,e⟩ := remove_step hd eu hu.cont hg hz he
  exact ⟨Q,u,hq,c,hu,e⟩

end
end SPR.N9.PinCone
