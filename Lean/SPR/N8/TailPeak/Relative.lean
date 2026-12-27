import SPR.N8.TailPeak.Log

/-!
# Linear comparison with a common denominator
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

/-- Derivatives relative to a reference with logarithmic data u,v.
All functions are still multiplied by the value of the reference. -/
def Relative (t u v : ℝ) (f : ℝ → ℝ) (a b : ℝ) :=
  Jet (fun z => f (t + t * z)) (a + u * f t) (b + 2 * u * a + (u ^ 2 - v) * f t)

namespace Relative

variable {t u v a b c d : ℝ} {f g : ℝ → ℝ}

theorem of_log (h : Log t f a b) {x y : ℝ} (he : a - u = x)
    (hf : x ^ 2 - (b - v) = y) : Relative t u v f (f t * x) (f t * y) := by
  subst x y
  unfold Relative
  convert (show Jet _ _ _ from h) using 1 <;> ring

theorem sub (h : Relative t u v f a b) (k : Relative t u v g c d) :
    Relative t u v (fun x => f x - g x) (a - c) (b - d) := by
  unfold Relative
  convert Jet.sub h k using 1 <;> ring

theorem sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} {a b : ι → ℝ}
    (h : ∀ i, Relative t u v (f i) (a i) (b i)) :
    Relative t u v (fun x => ∑ i, f i x) (∑ i, a i) (∑ i, b i) := by
  unfold Relative at *
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum] using Jet.sum h

open Filter Topology

theorem maximum (h : Relative t u v f a b) (k : Log t g u v) (hg : 0 < g t)
    (hs : ∀ᶠ x in 𝓝 t, 0 < g x) (hm : IsLocalMax (fun x => f x / g x) t) :
    a = 0 ∧ b ≤ 0 := by
  have he := of_log (k.times (f t/g t)) (u := u) (v := v) (sub_self _) (by ring : (0:ℝ)^2-(v-v) = 0)
  have hd := h.sub he
  have hf : f t-f t/g t*g t = 0 := by rw [div_mul_cancel₀ _ hg.ne',sub_self]
  simp only [mul_zero,sub_zero,Relative,hf,add_zero] at hd
  have ht : Tendsto (fun z => t+t*z) (𝓝 0) (𝓝 t) :=
    by simpa using (show Continuous (fun z : ℝ => t+t*z) by fun_prop).tendsto 0
  have hh := hd.maximum (by
    filter_upwards [ht.eventually (hm.and hs)] with z hz
    simp only [mul_zero,add_zero,hf,sub_nonpos]
    exact (div_le_iff₀ hz.2).mp hz.1)
  exact ⟨hh.1,by simpa [hh.1] using hh.2⟩
end Relative

end
end SPR.N8.TailPeak
