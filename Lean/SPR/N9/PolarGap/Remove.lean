import SPR.N9.PolarGap.Polar
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Lowering a supporting quartic to a quadratic

Subtract the linear part of the common function at the first site,
then remove its double zero. Only a local inequality is needed.
-/
namespace SPR.N9.PolarGap
noncomputable section
open Polynomial Set Filter Topology

variable {J I : ℝ[X]} {a c d t : ℝ} {f g : ℝ → ℝ}

structure Support (J : ℝ[X]) (c d : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop where
  equal : J.eval t = cross c d t * f t
  near : ∀ᶠ z in 𝓝 t, cross c d z * f z ≤ J.eval z

theorem Support.hit (H : Support J c d f t) (df : HasDerivAt f (g t) t) :
    Hit J c d f g t := by
  have hmin : IsLocalMin (fun z => J.eval z - cross c d z * f z) t := by
    filter_upwards [H.near] with z hz
    change J.eval t - cross c d t * f t ≤ J.eval z - cross c d z * f z
    rw [H.equal,sub_self]
    exact sub_nonneg.mpr hz
  exact ⟨H.equal,sub_eq_zero.mp (hmin.hasDerivAt_eq_zero
    ((J.hasDerivAt t).sub ((cross_deriv c d t).mul df)))⟩

theorem strip (hj : J.natDegree ≤ 4) (h : Hit J c d f g a) :
    ∃ I : ℝ[X], I.natDegree ≤ 2 ∧
      ∀ z, J.eval z = cross c d z * line a f g z + (z-a)^2*I.eval z := by
  let U : ℝ[X] := (X-C c)*(X-C d)*(C (f a)+(X-C a)*C (g a))
  have hu : U.natDegree ≤ 4 := by unfold U; compute_degree!
  have ev (z : ℝ) : U.eval z = cross c d z * line a f g z := by
    simp only [U,cross,line,eval_mul,eval_sub,eval_X,eval_add,eval_C]
  have du : U.derivative.eval a = speed c d a*f a+cross c d a*g a := by
    simp [U,derivative_mul,cross,speed]
    ring_nf; simp
  have hz : (J-U).eval a = 0 := by rw [eval_sub,h.1,ev,line,sub_self,zero_mul,add_zero,sub_self]
  have hd : (J-U).derivative.eval a = 0 := by rw [derivative_sub,eval_sub,h.2,du,sub_self]
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr hz
  have hr : R.eval a = 0 := by simpa [hR,derivative_mul] using hd
  obtain ⟨I,hI⟩ := dvd_iff_isRoot.mpr hr
  have e : J-U = (X-C a)^2*I := by rw [hR,hI,pow_two,mul_assoc]
  refine ⟨I,?_,?_⟩
  · by_cases hi : I = 0
    · simp [hi]
    have deg := natDegree_sub_le_of_le hj hu
    rw [e,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hi,natDegree_pow,
      natDegree_X_sub_C] at deg
    omega
  intro z
  rw [sub_eq_iff_eq_add'.mp e,eval_add,ev,eval_mul,eval_pow,eval_sub,eval_C,eval_X]

end
end SPR.N9.PolarGap
