import SPR.General.RadiusBound.RegularizedTransfer
import SPR.General.RadiusBound.SignedLog
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Rational kernels and their oriented logarithmic trace

The logarithmic trace is normalized by its value at zero. Its real
boundary derivative gives exactly the total signed interval length.
-/
namespace SPR.General.RadiusBound

open Complex Set Filter
open scoped Topology
noncomputable section

private theorem one_sub_mul_slit (v : ℝ) {z : ℂ} (hz : 0 < z.im) :
    1-(v : ℂ)*z ∈ slitPlane := by
  by_cases hv : v = 0
  · simp [hv]
  · apply mem_slitPlane_iff.mpr
    right
    simpa [Complex.mul_im] using mul_ne_zero hv hz.ne'

set_option maxHeartbeats 1000000 in
theorem traceKernel_normalized (v : ℝ) : NormalizedPick (fun z ↦ traceKernel z v) 1 := by
  have hn (z : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ 1-(v : ℂ)*z) z := by fun_prop
  refine ⟨fun z hz ↦ analyticAt_id.fun_div (hn z) (slitPlane_ne_zero (one_sub_mul_slit v hz)),
    ?_, by unfold traceKernel; fun_prop (disch := simp),
    by simp [traceKernel], ?_⟩
  · intro z hz
    unfold traceKernel
    rw [Complex.div_im, ← sub_div]
    apply div_nonneg _ (normSq_nonneg _)
    simp [Complex.mul_re, Complex.mul_im]
    linarith only [hz]
  · unfold traceKernel
    have hd : HasDerivAt (fun z : ℂ ↦ 1-(v : ℂ)*z) (-(v : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (v : ℂ)).const_sub 1
    simpa using! (hasDerivAt_id (0 : ℂ)).fun_div hd (by simp)

theorem positiveKernelSum_normalized {N : ℕ} (v w : Fin N → ℝ)
    (hw : ∀ j, 0 ≤ w j) :
    NormalizedPick (fun z ↦ ∑ j, (w j : ℂ)*traceKernel z (v j)) (∑ j, w j) := by
  have ha (z : ℂ) (hz : z=0 ∨ 0<z.im) :
      AnalyticAt ℂ (fun z ↦ ∑ j, (w j : ℂ)*traceKernel z (v j)) z := by
    have hsum := Finset.analyticAt_sum (𝕜 := ℂ) (N := Finset.univ)
      (f := fun j z ↦ (w j : ℂ)*traceKernel z (v j)) (c := z) (fun j _ ↦ by
        apply analyticAt_const.mul
        rcases hz with rfl | hz
        · exact (traceKernel_normalized (v j)).analyticZero
        · exact (traceKernel_normalized (v j)).analyticUpper z hz)
    have hs : (∑ j, (fun z ↦ (w j : ℂ)*traceKernel z (v j))) =
        (fun z ↦ ∑ j, (w j : ℂ)*traceKernel z (v j)) := by
      funext z
      simp only [Finset.sum_apply]
    rwa [hs] at hsum
  refine ⟨fun z hz ↦ ha z (Or.inr hz), ?_, ha 0 (Or.inl rfl),
    by simp [traceKernel], ?_⟩
  · intro z hz
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j)
      ((traceKernel_normalized (v j)).im_nonneg z hz)
  · push_cast
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
      ((traceKernel_normalized (v j)).derivative.const_mul (w j : ℂ)))

/-- The sum of principal logarithms, with real oriented multiplicities. -/
def traceLog {N : ℕ} (s v : Fin N → ℝ) (z : ℂ) : ℂ :=
  ∑ j, -(s j : ℂ)*Complex.log (1-(v j : ℂ)*z)

private theorem traceLog_analytic {N : ℕ} (s v : Fin N → ℝ) {z : ℂ}
    (hz : z = 0 ∨ 0 < z.im) : AnalyticAt ℂ (traceLog s v) z := by
  let f (j : Fin N) (z : ℂ) := -(s j : ℂ)*Complex.log (1-(v j : ℂ)*z)
  have hf : AnalyticAt ℂ (∑ j, f j) z := by
    apply Finset.analyticAt_sum
    intro j _
    have hn : AnalyticAt ℂ (fun z : ℂ ↦ 1-(v j : ℂ)*z) z := by fun_prop
    apply analyticAt_const.mul (hn.clog _)
    rcases hz with rfl | hz
    · simp
    · exact one_sub_mul_slit (v j) hz
  have hsum : (∑ j, f j) = traceLog s v := by
    funext z
    simp [f, traceLog, Finset.sum_apply]
  rwa [hsum] at hf

theorem traceLog_analyticUpper {N : ℕ} (s v : Fin N → ℝ) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (traceLog s v) z := traceLog_analytic s v (Or.inr hz)

theorem traceLog_analyticZero {N : ℕ} (s v : Fin N → ℝ) :
    AnalyticAt ℂ (traceLog s v) 0 := traceLog_analytic s v (Or.inl rfl)

theorem traceLog_zero {N : ℕ} (s v : Fin N → ℝ) : traceLog s v 0 = 0 := by
  simp [traceLog]

theorem traceLog_derivative {N : ℕ} (s v : Fin N → ℝ) :
    HasDerivAt (traceLog s v) ((∑ j, s j*v j : ℝ) : ℂ) 0 := by
  have hd (j : Fin N) : HasDerivAt (fun z : ℂ ↦ 1-(v j : ℂ)*z) (-(v j : ℂ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (v j : ℂ)).const_sub 1
  have he (j : Fin N) : HasDerivAt (fun z : ℂ ↦ Complex.log (1-(v j : ℂ)*z))
      (-(v j : ℂ)) 0 := by
    have h := (hasDerivAt_log (show (1-(v j : ℂ)*0) ∈ slitPlane by simp)).comp 0 (h := fun z : ℂ ↦ 1-(v j : ℂ)*z) (hd j)
    simpa using! h
  unfold traceLog
  push_cast
  simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ (he j).const_mul (-(s j : ℂ)))

theorem traceIntegral_one {N : ℕ} (s v : Fin N → ℝ) :
    traceIntegral s v (fun _ ↦ 1) = ((∑ j, s j*v j : ℝ) : ℂ) := by
  simp [traceIntegral, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private theorem integral_traceKernel {z : ℂ} (hz : 0 < z.im) (v : ℝ) :
    (∫ u : ℝ in 0..v, traceKernel z u) = -Complex.log (1-(v : ℂ)*z) := by
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ ↦ -Complex.log (1-(u : ℂ)*z)) (traceKernel z u) u := by
    have hl : HasDerivAt (fun u : ℝ ↦ 1-(u : ℂ)*z) (-z) u := by
      simpa using (((hasDerivAt_id u).ofReal_comp).mul_const z).const_sub (1 : ℂ)
    have hh := ((hasDerivAt_log (one_sub_mul_slit u hz)).scomp u (h := fun x : ℝ ↦ 1-(x : ℂ)*z) hl).neg
    simpa [traceKernel, smul_eq_mul, div_eq_mul_inv, mul_comm] using! hh
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    ((continuous_traceKernel hz).intervalIntegrable 0 v)
  simpa using hh

theorem traceLog_eq_integral {N : ℕ} (s v : Fin N → ℝ) {z : ℂ} (hz : 0 < z.im) :
    traceLog s v z = traceIntegral s v (traceKernel z) := by
  unfold traceLog traceIntegral
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_traceKernel hz]
  ring

/-- Equality of the kernels in the open half-plane determines the derivative at zero. -/
theorem traceLog_mass_eq {N P : ℕ} (s v : Fin N → ℝ) (u d : Fin P → ℝ)
    (hexp : ∀ z : ℂ, 0 < z.im →
      exp (traceLog s v z) = 1+∑ j, (d j : ℂ)*traceKernel z (u j)) :
    ∑ j, s j*v j = ∑ j, d j := by
  let f (z : ℂ) := Complex.exp (traceLog s v z)
  let g (z : ℂ) := 1+∑ j, (d j : ℂ)*traceKernel z (u j)
  have hp := positiveKernelSum_normalized u (fun j ↦ max (d j) 0)
    (fun _ ↦ le_max_right _ _)
  have hm := positiveKernelSum_normalized u (fun j ↦ max (-d j) 0)
    (fun _ ↦ le_max_right _ _)
  have hw (j : Fin P) : max (d j) 0-max (-d j) 0 = d j := by
    by_cases hj : 0 ≤ d j
    · simp [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj)]
    · have hj' := le_of_not_ge hj
      simp [max_eq_right hj', max_eq_left (neg_nonneg.mpr hj')]
  have hg : g = fun z ↦ 1+
      (∑ j, (max (d j) 0 : ℝ) * traceKernel z (u j))-
        (∑ j, (max (-d j) 0 : ℝ) * traceKernel z (u j)) := by
    funext z
    unfold g
    rw [add_sub_assoc]
    congr 1
    simp only [← Finset.sum_sub_distrib, ← sub_mul, ← Complex.ofReal_sub, hw]
  have hf := (traceLog_analyticZero s v).cexp
  have hg₀ : AnalyticAt ℂ g 0 := by
    rw [hg]
    exact (analyticAt_const.add hp.analyticZero).sub hm.analyticZero
  have freq : ∃ᶠ z : ℂ in 𝓝[≠] 0, f z = g z := by
    rw [frequently_nhdsWithin_iff]
    have hc : (0 : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨I*((ε/2 : ℝ) : ℂ), ?_, ?_⟩
      · simp [Complex.mul_im, hε]
      · simp only [dist_zero_left, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (half_pos hε)]
        linarith only [hε]
    apply (mem_closure_iff_frequently.mp hc).mono
    intro z hz
    have hz' : 0 < z.im := hz
    refine ⟨hexp z hz', ?_⟩
    change z ≠ 0
    intro e
    rw [e, zero_im] at hz'
    exact (lt_irrefl _) hz'
  have he : f =ᶠ[𝓝 0] g := hf.frequently_eq_iff_eventually_eq hg₀ |>.mp freq
  have hdf : HasDerivAt f ((∑ j, s j*v j : ℝ) : ℂ) 0 := by
    simpa [f, traceLog_zero] using (traceLog_derivative s v).cexp
  have hdg : HasDerivAt g ((∑ j, d j : ℝ) : ℂ) 0 := by
    rw [hg]
    have hs : (∑ j, max (d j) 0)-(∑ j, max (-d j) 0) = ∑ j, d j := by
      simp only [← Finset.sum_sub_distrib, hw]
    rw [← hs, Complex.ofReal_sub]
    exact (hp.derivative.const_add 1).sub hm.derivative
  exact Complex.ofReal_injective ((hdf.congr_of_eventuallyEq he.symm).unique hdg)

/-- A triangle majorant for a disk test gives a bound on its signed logarithmic trace. -/
theorem traceLog_triangle_bound {N P : ℕ} (s v : Fin N → ℝ) (u d : Fin P → ℝ)
    (hmass_eq : ∑ j, s j * v j = ∑ j, d j)
    (hexp : ∀ z : ℂ, 0 < z.im →
      exp (traceLog s v z) = 1+∑ j, (d j : ℂ)*traceKernel z (u j))
    {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) (x : ℝ) {k β C : ℝ} (hk : 0 < k)
    (h₀ : ∀ r : ℝ, -(Q (cayleyAt x r)).im ≤ β)
    (hp : ∀ r : ℝ, (positiveLogWeight k*Q (cayleyAt x r)).re ≤ C-k*β)
    (hm : ∀ r : ℝ, (negativeLogWeight k*Q (cayleyAt x r)).re ≤ C-β/k) :
    (traceIntegral s v (fun r ↦ Q (cayleyAt x r))).re ≤ C*∑ j, |d j| := by
  let wp (j : Fin P) := max (d j) 0
  let wm (j : Fin P) := max (-d j) 0
  let mp := ∑ j, wp j
  let mm := ∑ j, wm j
  let gp (z : ℂ) := ∑ j, (wp j : ℂ)*traceKernel z (u j)
  let gm (z : ℂ) := ∑ j, (wm j : ℂ)*traceKernel z (u j)
  have hw (j : Fin P) : wp j-wm j = d j ∧ wp j+wm j = |d j| := by
    by_cases hj : 0 ≤ d j
    · simp [wp, wm, hj, abs_of_nonneg hj, max_eq_left hj, max_eq_right (neg_nonpos.mpr hj)]
    · have hj' := le_of_not_ge hj
      simp [wp, wm, hj', abs_of_nonpos hj', max_eq_right hj', max_eq_left (neg_nonneg.mpr hj')]
  have hm₁ : mp-mm = ∑ j, d j := by
    simp only [mp, mm, ← Finset.sum_sub_distrib, fun j ↦ (hw j).1]
  have hm₂ : mp+mm = ∑ j, |d j| := by
    simp only [mp, mm, ← Finset.sum_add_distrib, fun j ↦ (hw j).2]
  have hex (z : ℂ) (hz : 0 < z.im) : exp (traceLog s v z) = 1+gp z-gm z := by
    rw [hexp z hz, add_sub_assoc]
    congr 1
    simp only [gp, gm, ← Finset.sum_sub_distrib, ← sub_mul, ← Complex.ofReal_sub,
      fun j ↦ (hw j).1]
  have hd : HasDerivAt (traceLog s v) ((mp : ℂ)-(mm : ℂ)) 0 := by
    rw [← Complex.ofReal_sub, hm₁, ← hmass_eq]
    exact traceLog_derivative s v
  obtain ⟨H₀,Hp,Hm,hH₀,hHp,hHm,hH⟩ :=
    signedLog_decomposition hk
      (positiveKernelSum_normalized u wp (fun _ ↦ le_max_right _ _))
      (positiveKernelSum_normalized u wm (fun _ ↦ le_max_right _ _))
      (fun _ ↦ traceLog_analyticUpper s v) hex (traceLog_analyticZero s v)
      (traceLog_zero s v) hd
  let H : Fin 3 → ℂ → ℂ := ![H₀,Hp,Hm]
  let m : Fin 3 → ℝ := ![k*mp+mm/k,mp,mm]
  let w : Fin 3 → ℂ := ![I,positiveLogWeight k,negativeLogWeight k]
  let cap : Fin 3 → ℝ := ![β,C-k*β,C-β/k]
  have hn (j : Fin 3) : NormalizedPick (H j) (m j) := by
    fin_cases j <;> assumption
  have hkernel (z : ℂ) (hz : 0 < z.im) :
      ∑ j, w j*H j z = traceIntegral s v (traceKernel z) := by
    rw [← traceLog_eq_integral s v hz, hH z, Fin.sum_univ_three]
    rfl
  have hmass : ∑ j, w j*(m j : ℂ) = traceIntegral s v (fun _ ↦ 1) := by
    rw [traceIntegral_one, hmass_eq, ← hm₁, Fin.sum_univ_three]
    simp [w,m,positiveLogWeight,negativeLogWeight,div_eq_mul_inv]
    ring
  have hcap (j : Fin 3) (r : ℝ) : (w j*Q (cayleyAt x r)).re ≤ cap j := by
    fin_cases j
    · simpa [w,cap,Complex.mul_re] using h₀ r
    · exact hp r
    · exact hm r
  have hbound := oriented_trace_test_bound s v H m cap w hn hkernel hmass hQ x hcap
  convert hbound using 1
  rw [Fin.sum_univ_three, ← hm₂]
  dsimp [m,cap]
  ring

end
end SPR.General.RadiusBound
