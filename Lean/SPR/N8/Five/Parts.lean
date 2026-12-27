import SPR.N8.Five.Data

/-!
# Degree witnesses for the residual quartic and the weak odd part
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Data

variable (B : Data)

theorem Lform : Form 2 1 B.L.val := by
  have ht : Form 1 1 (fun t => t) := by simpa using Form.linear 0
  have hc : Form 2 0 (fun _ => B.L.p) := ⟨C B.L.p, by simp, by simp,by simp⟩
  unfold Pair.val quad
  simpa only [pow_two,mul_one,sub_zero,add_zero]
    using ((ht.mul ht).sub ((ht.times (2*B.L.m)).raise (show 1 < 2 by decide))).add hc

theorem Rform : Form 4 1 (B.R B.L) := by
  have ht := Form.linear B.τ
  unfold Layout.R
  simpa only [pow_two,mul_one] using (ht.mul ht).mul B.Lform

theorem Tform : Form 4 (-1) B.T := by
  have ht : Form 1 1 (fun t => t) := by simpa using Form.linear 0
  have he : B.T = fun t => -(t*((t-B.c)*(t-B.d)*(t-B.j))) := by
    funext t
    unfold Layout.T
    ring
  rw [he]
  simpa only [mul_one,neg_one_mul] using
    (ht.mul (((Form.linear B.c).mul (Form.linear B.d)).mul (Form.linear B.j))).times (-1)

open Filter Topology

/-- Cancel a simple linear factor even at its zero. -/
theorem cancel {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a : ℝ} (he : ∀ t, (t - a) * f t = (t - a) * g t) : ∀ t, f t = g t := by
  intro t
  by_cases h : t = a
  · subst t
    apply tendsto_nhds_unique_of_eventuallyEq
      (hf.continuousAt.mono_left (nhdsWithin_le_nhds : 𝓝[≠] a ≤ 𝓝 a))
      (hg.continuousAt.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin (s := {a}ᶜ)] with x hx
    exact mul_left_cancel₀ (sub_ne_zero.mpr (show x ≠ a from hx)) (he x)
  exact mul_left_cancel₀ (sub_ne_zero.mpr h) (he t)

end Data

end
end SPR.N8.Five
