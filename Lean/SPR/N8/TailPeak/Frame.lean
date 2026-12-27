import SPR.N8.Five.Data

/-!
# The 04466 input and the reference polynomial

Only the relative order of s and d will be needed from the middle rows.
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five Middle

/-- The root at the origin is kept in the width on the octic chart.
In a translated chart the constant term need not vanish. -/
def core (B : Layout) (z : ℝ) := (B.c-z)*(B.d-z)*(B.j-z)

/-- All four nonnegative spectra share the same scales. -/
structure Frame extends Layout where
  L : Twin.Pair
  D : ℝ[X]
  E : ℝ[X]
  γ : ℝ
  δ : ℝ
  gp : 0 < γ
  dp : 0 < δ
  dw : Width D
  ew : Width E
  jm : j < m
  left : ∀ t, 0 < t → 0 ≤ toLayout.S L t + δ * toLayout.X t * E.eval t
  right : ∀ t, 0 < t →
    0 ≤ toLayout.S L t + γ * core toLayout t * D.eval t + δ * toLayout.X t * E.eval t
  zm : toLayout.S L m + γ * core toLayout m * D.eval m + δ * toLayout.X m * E.eval m = 0
  zp : toLayout.S L p + γ * core toLayout p * D.eval p + δ * toLayout.X p * E.eval p = 0

namespace Frame

variable (F : Frame)

/-- Embed the ordinary octic reading in the quartic comparison. -/
def ofCubic (A : Layout) (L : Twin.Pair) (D E : ℝ[X]) (γ δ : ℝ)
    (gp : 0 < γ) (dp : 0 < δ) (dd : D.natDegree ≤ 3) (dw : Width D)
    (ew : Width E) (jm : A.j < A.m)
    (left : ∀ t, 0 < t → 0 ≤ A.S L t + δ * A.X t * E.eval t)
    (right : ∀ t, 0 < t →
      0 ≤ A.S L t + γ * A.T t * D.eval t + δ * A.X t * E.eval t)
    (zm : A.S L A.m + γ * A.T A.m * D.eval A.m + δ * A.X A.m * E.eval A.m = 0)
    (zp : A.S L A.p + γ * A.T A.p * D.eval A.p + δ * A.X A.p * E.eval A.p = 0) : Frame := by
  have w : Width (X * D) := by
    refine ⟨natDegree_mul_le.trans ?_,?_,?_⟩
    · rw [natDegree_X]
      omega
    · rintro (_|n)
      · simp
      rw [coeff_X_mul]
      exact dw.coeff n
    intro t ht
    rw [eval_mul,eval_X]
    exact mul_pos ht (dw.pos _ ht)
  have h (t : ℝ) : γ * core A t * (X * D).eval t = γ * A.T t * D.eval t := by
    rw [eval_mul,eval_X,Layout.T,core]
    ring
  refine ⟨A,L,X*D,E,γ,δ,gp,dp,w,ew,jm,left,?_,?_,?_⟩
  · simp_rw [h]
    exact right
  · rw [h]
    exact zm
  · rw [h]
    exact zp

def W (t : ℝ) := t^4*(t-F.c)*(t-F.d)
def K (t : ℝ) := F.S F.L t+F.γ*core F.toLayout t*F.D.eval t+F.δ*F.X t*F.E.eval t

theorem wp {t : ℝ} (ht : F.j < t) : 0 < F.W t :=
  mul_pos (mul_pos (pow_pos (F.pj.trans ht) _) (sub_pos.mpr
    (F.cd.trans (F.dj.trans ht)))) (sub_pos.mpr (F.dj.trans ht))

theorem xneg {t : ℝ} (ht : F.h < t) (hl : t < F.l) : F.X t < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (sub_neg.mpr (F.ra.trans (F.ac.trans
      (F.cs.trans (F.sv.trans (F.vh.trans ht)))))) (sub_neg.mpr (F.sv.trans (F.vh.trans ht))))
    (sub_neg.mpr ht)) (sub_pos.mpr hl)

theorem sp {t : ℝ} (ht : F.h < t) (hl : t < F.l) : 0 < F.S F.L t := by
  have hp := F.hpos.trans ht
  linarith only [F.left t hp,mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg F.dp (F.xneg ht hl)) (F.ew.pos t hp)]
end Frame

end
end SPR.N8.TailPeak
