import SPR.N9.Bow.Ratio

/-!
# Passing a repeated interpolation point without dividing by its separation
-/
namespace SPR.N9.Bow
noncomputable section

open Polynomial Set Filter
open scoped Topology
variable {a x y v : ℝ} {F G : ℝ → ℝ}

theorem separates {G B : ℝ → ℝ} (ha : a < x) (hx : x ≤ y) (hy : y < v)
    (hs : (v-a)*F a*B a < G a)
    (ht : ∃ e, ∀ t, G t = G x + e*(t-x))
    (hf : ∃ L, ContinuousAt L y ∧ ∀ t, x < t → t < v →
      (v-t)*F t*B t - G t = (t-x)*(t-y)*L t)
    (h : ∀ t, (t = a ∨ x < t) → t < v →
      G x + ((v-a)*F a*B a - G x)/(a-x)*(t-x) ≤ (v-t)*F t*B t) :
    False := by
  obtain ⟨L,hL,hf⟩ := hf
  obtain ⟨e,he'⟩ := ht
  let D := ((v-a)*F a*B a - G x)/(a-x)
  have hp : 0 < D-e := by
    rw [he' a] at hs
    exact sub_pos.mpr ((lt_div_iff_of_neg (sub_neg.mpr ha)).mpr (by linarith only [hs]))
  have hl : ∀ᶠ t in 𝓝[>] y, D-e ≤ (t-y)*L t := by
    filter_upwards [Ioo_mem_nhdsGT hy] with t hgt
    have hxt := hx.trans_lt hgt.1
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hxt)
    rw [← mul_assoc,← hf t hxt hgt.2,he' t]
    unfold D
    linarith only [h t (.inr hxt) hgt.2]
  have hn : D-e ≤ (y-y)*L y :=
    ge_of_tendsto (((continuousAt_id.sub continuousAt_const).mul hL).continuousWithinAt
      (s := Ioi y)) hl
  simp only [sub_self,zero_mul] at hn
  exact hp.not_ge hn

end
end SPR.N9.Bow
