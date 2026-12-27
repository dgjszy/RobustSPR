import SPR.N8.Stack.FrameBasic

/-!
# Transfer of both quartic peak comparisons
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

theorem width :
    2 * (1 - B.frame.I) * (1 + B.frame.q) + (max 0 (1 - B.frame.I - (B.frame.G - B.frame.q))) ^ 2 <
      (B.frame.W - B.frame.q) * (B.frame.W + B.frame.I) := by
  rw [B.fq]
  let q := B.I/B.F
  change 2*(1-q)*(1+B.X/B.F)+(max 0 (1-q-((B.γ-A.d)/B.F-B.X/B.F)))^2 <
    (B.W/B.F-B.X/B.F)*(B.W/B.F+q)
  have hf := B.fp
  have he : 1-q-((B.γ-A.d)/B.F-B.X/B.F) = (A.i-A.u-(B.γ-A.x))/B.F := by
    unfold q
    field_simp
    unfold X I F
    ring
  rw [he,show max 0 ((A.i-A.u-(B.γ-A.x))/B.F) = max 0 (A.i-A.u-(B.γ-A.x))/B.F by
    rw [← max_div_div_right hf.le,zero_div]]
  unfold q
  field_simp
  have h := B.shape
  unfold crest at h
  unfold X I W F
  linarith only [h]

theorem peak_bound {t : ℝ} (hi : B.frame.I < t) (ht : t < 1) :
    (1 - t) * (t - B.frame.I) * (t + B.frame.q) * (B.frame.W + t) <
      (B.frame.G - B.frame.q) * (1 + B.frame.G) * (B.frame.I + B.frame.G) *
        (B.frame.W - B.frame.G) := by
  change B.I/B.F < t at hi
  have h₁ := (div_lt_iff₀ B.fp).mp hi
  have h₂ := mul_lt_of_lt_one_left B.fp ht
  have ht' : A.u < A.d-t*B.F := by unfold F at h₂ ⊢; linarith only [h₂]
  have hi' : A.d-t*B.F < A.i := by unfold I at h₁; linarith only [h₁]
  have hp := B.bump _ ht' hi'
  rw [B.fq]
  change (1-t)*(t-B.I/B.F)*(t+B.X/B.F)*(B.W/B.F+t) <
    ((B.γ-A.d)/B.F-B.X/B.F)*(1+(B.γ-A.d)/B.F)*
    (B.I/B.F+(B.γ-A.d)/B.F)*(B.W/B.F-(B.γ-A.d)/B.F)
  have hf := B.fp
  field_simp
  unfold X I W F
  unfold F at hp
  convert hp using 1 <;> ring

end Model

end
end SPR.N8.Stack
