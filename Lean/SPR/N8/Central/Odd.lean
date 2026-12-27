import SPR.N8.Central.Mass

/-!
# Cancelling the common odd factors

At the two zeros of the even product, the mass-normalized value times
its distance to u is proportional to a ratio of shorter products.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle Chord

namespace Data

variable (A : Data)

def oddCore (t : ℝ) := (A.c-t)*(A.ξ-t)*(A.β-t)*(A.d-t)*(A.j-t)
def weight (t : ℝ) := (A.n-t)*(A.v-t)^2*(A.u-t)

theorem es : A.e < A.s := A.ea.trans (A.ab.trans A.bs)
theorem sβ : A.s < A.β := A.su.trans (A.ui.trans A.iβ)
theorem dj : A.d < A.j := A.dh.trans A.hj
theorem sN : A.s < A.N := A.sd.trans A.dN

theorem weight_pos {t : ℝ} (ht : t ≤ A.s) : 0 < A.weight t :=
  mul_pos (mul_pos (sub_pos.mpr (ht.trans_lt (A.sN.trans A.Nn)))
    (pow_pos (sub_pos.mpr (ht.trans_lt (A.su.trans A.uv))) 2))
    (sub_pos.mpr (ht.trans_lt A.su))

theorem scaled_odd {m t : ℝ} (ht : 0 < t) (hn : t < A.N)
    (hr : A.S.eval t = m * oddProduct A.toLayout t) :
    A.p₄.coeff 4 * (A.g t * (A.u - t)) * A.weight t = m * A.oddCore t := by
  apply mul_right_cancel₀ (mul_pos ht (sub_pos.mpr hn)).ne'
  rw [A.g_eq ht hn] at hr
  unfold oddProduct at hr
  unfold weight oddCore
  rw [sq (A.u-t)] at hr
  generalize A.N-t = w, A.u-t = z, A.β-t = q, A.ξ-t = b at hr ⊢
  exact Eq.trans (by ring) (hr.trans (by ring))

theorem core_s :
    A.oddCore A.s = (A.s - A.c) * (A.s - A.ξ) * (A.β - A.s) * (A.d - A.s) * (A.j - A.s) := by
  rw [oddCore,← neg_sub A.s A.c,← neg_sub A.s A.ξ,neg_mul_neg]

theorem core_pos : 0 < A.oddCore A.s := by
  rw [A.core_s]
  exact mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr (A.ca.trans (A.ab.trans A.bs)))
    (sub_pos.mpr (A.ξb.trans A.bs))) (sub_pos.mpr A.sβ)) (sub_pos.mpr A.sd))
    (sub_pos.mpr (A.sd.trans A.dj))

def shortWeight (t : ℝ) := (A.v-t)^2*(A.u-t)

/-- The last even factor pays for a possible fourth odd root. -/
theorem compare_odd
    (h : A.oddCore A.e * A.shortWeight A.s ≤ A.oddCore A.s * A.shortWeight A.e) :
    A.g A.e * (A.u - A.e) ≤ A.g A.s * (A.u - A.s) := by
  obtain ⟨m,v,he,hs,hd⟩ := A.odd
  have h₁ := A.scaled_odd A.ep (A.es.trans A.sN) he
  have h₂ := A.scaled_odd A.sp A.sN hs
  have hg : 0 ≤ A.g A.s :=
    div_nonneg (div_nonneg (div_nonneg (A.fact.ray.nonneg _ A.sp.le) A.pos.le)
      (mul_nonneg (sub_nonneg.mpr A.sp.le) (sub_nonneg.mpr (A.sN.trans A.Nn).le)))
        (sub_nonneg.mpr A.sN.le)
  have hv : 0 ≤ v := by
    apply nonneg_of_mul_nonneg_left _ A.core_pos
    rw [← h₂]
    exact mul_nonneg (mul_nonneg A.pos.le (mul_nonneg hg (sub_nonneg.mpr A.su.le)))
      (A.weight_pos le_rfl).le
  have hd' : m*(A.n-A.s) ≤ v*(A.n-A.e) := by
    rcases hd with h'|h'
    · rw [h']
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left A.es.le _) hv
    exact h'
  have he' : 0 < A.oddCore A.e := mul_pos (mul_pos (mul_pos (mul_pos
    (sub_pos.mpr A.ec) (sub_pos.mpr (A.ea.trans A.aξ)))
    (sub_pos.mpr (A.es.trans A.sβ))) (sub_pos.mpr A.ed)) (sub_pos.mpr (A.ed.trans A.dj))
  have hs' : 0 < A.shortWeight A.s :=
    mul_pos (pow_pos (sub_pos.mpr (A.su.trans A.uv)) 2) (sub_pos.mpr A.su)
  apply le_of_mul_le_mul_left _ A.pos
  apply le_of_mul_le_mul_right _ (mul_pos (A.weight_pos A.es.le) (A.weight_pos le_rfl))
  rw [← mul_assoc,h₁,mul_comm (A.weight A.e),← mul_assoc,h₂]
  have hx := mul_le_mul_of_nonneg_right hd' (mul_pos he' hs').le
  have hy := mul_le_mul_of_nonneg_left h (mul_nonneg hv (sub_pos.mpr (A.es.trans
    (A.sN.trans A.Nn))).le)
  simp only [weight,shortWeight] at hx hy ⊢
  linarith only [hx,hy]

end Data

end
end SPR.N8.Central
