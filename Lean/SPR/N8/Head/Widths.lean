import SPR.N8.Head.Layout
import SPR.N8.Head.Lengths
import SPR.N8.Orientation.OddGap
import SPR.N8.ThreePairs.Signs

/-!
# The terminal upper odd root and the second odd root

Compare two readings of each of the actual widths. For the odd width
use b and the third upper even root. For the even width use the first
contact and the second upper odd root. Reversal preserves monotonicity
because the full reflected polynomial is used.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound View Middle

noncomputable section

namespace Witness

variable {K : Box 8} (W : Witness K) (d : Bool)

include W in
theorem odd_width : Middle.Width (D K d) :=
  ⟨(D_degree _ _).trans (by decide),D_nonneg _ _,fun _ ht ↦ W.odd_gap_pos d ht⟩

theorem odd_factor (e : Bool) (t : ℝ) :
    (H K d e).eval t = -(H K d e).coeff 3 *
      ((W.band d 1 e-t)*(W.band d 3 e-t)*(W.band d 5 e-t)) := by
  let P := H K d e
  let r : Fin 3 → ℝ := ![W.band d 1 e,W.band d 3 e,W.band d 5 e]
  have hm : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact W.band_lt d (show rootIndex 1 e < rootIndex 3 e by cases e <;> decide)
    · exact W.band_lt d (show rootIndex 3 e < rootIndex 5 e by cases e <;> decide)
  have hz : ∀ i, P.eval (r i) = 0 := by
    intro i
    fin_cases i
    · exact W.band_odd_zero d 1 e (by decide)
    · exact W.band_odd_zero d 3 e (by decide)
    · exact W.band_odd_zero d 5 e (by decide)
  have hc : P.coeff 3 < 0 := H_top _ _ W.stable _
  have hn : P ≠ 0 := by intro h; simp [h] at hc
  have hd : P.natDegree ≤ 3 := H_degree _ _ _
  have he : P.natDegree = 3 := hd.antisymm (le_natDegree_of_ne_zero hc.ne)
  have ht : P.leadingCoeff = P.coeff 3 := by rw [leadingCoeff,he]
  change P.eval t = -P.coeff 3 * _
  conv_lhs => rw [factor_of_distinct_roots hn hd _ hm.injective hz,Fin.prod_univ_three]
  simp only [eval_mul,eval_sub,eval_X,eval_C,ht]
  simp [r,P]
  ring

end Witness

namespace Head.Layout

variable {K : Box 8} {W : Witness K} {d : Bool} {a b u v x y r c s m h j l : ℝ}
  (z : Layout W d a b u v x y r c s m h j l)

include z

/-- Bounds from the common odd width. -/
theorem odd (hb : (H K d false).eval b < 0) :
    (u-c) + (W.band d 3 true-c) + (c-b) < W.band d 5 true-c ∧
    4 * (u-c) < W.band d 5 true-c := by
  let g := W.band d 4 true
  have h₁ : 0 < (H K d false).eval g :=
    W.odd_middle d false (W.band_lt d (by decide)) (W.band_lt d (by decide))
  have h₂ := (W.odd_width d).mono (z.ap.trans z.ab).le z.bg.le
  rw [← eval_gap,← eval_gap] at h₂
  have h₃ : (H K d true).eval b < (H K d true).eval g := by
    dsimp only [g] at h₁ ⊢
    linarith only [h₁,h₂,hb]
  rw [W.odd_factor,W.odd_factor] at h₃
  exact odd_length z.bc z.cu z.ui (W.band_lt d (by decide)) (W.band_lt d (by decide))
    (W.band_lt d (by decide)) (lt_of_mul_lt_mul_left h₃ (neg_pos.mpr (H_top K d W.stable true)).le)

/-- The extra head row supplies the even-width inequality. -/
theorem even {t : ℝ} (ht : 0 < t) (hta : t < a) (he : (E K d false).eval t < 0) :
    (c-a) - (c-W.band d 0 true) + (u-c) < W.band d 3 true-c := by
  let k := W.band d 3 true
  have h₁ : 0 < (E K d false).eval k :=
    W.even_middle d false (W.band_lt d (by decide)) (W.band_lt d (by decide))
  have htk := hta.trans (z.ab.trans (z.bu.trans (z.uv.trans z.vk)))
  have h₂ := (W.even_width d).mono ht.le htk.le
  rw [← even_gap,eval_sub,eval_sub] at h₂
  have h₃ : (E K d true).eval t < (E K d true).eval k := by
    dsimp only [k] at h₁ ⊢
    linarith only [h₁,h₂,he]
  have hf := W.even_four d true
  have hp := E_zero W.stable d true
  have hn : E K d true ≠ 0 := by intro hz; simp [hz] at hp
  have hh := (hf.top hp (W.band_pos d 0 true)).1
  have hh' (w : ℝ) : (E K d true).eval w = (E K d true).leadingCoeff *
      ((W.band d 0 true-w)*(W.band d 2 true-w)*(W.band d 4 true-w)*(W.band d 6 true-w)) := by
    rw [hf.factor hn]
    ring
  rw [hh',hh'] at h₃
  exact even_length hta z.af hf.rs z.uf (W.band_lt d (by decide))
    (W.band_lt d (by decide)) hf.hk (lt_of_mul_lt_mul_left h₃ hh.le)

end Head.Layout
end
end SPR.N8
