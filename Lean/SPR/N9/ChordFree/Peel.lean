import SPR.N9.ChordFree.Both

/-!
# Strict positivity of the actual translated quadratic at the origin
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)

theorem opening : 0 < M.upperSheet.eval M.pivot := by
  rw [show M.pivot = 0 + M.pivot from (zero_add _).symm,upperSheet,M.raw,zero_add,M.Hminus]
  simp only [sub_self,mul_zero,zero_mul,zero_add]
  rw [M.toFrame.high,M.Fplus]
  have hc := M.ωr.trans (M.ra.trans (M.aρ.trans M.ρc))
  have hk := M.ωα.trans (M.αρ.trans (M.ρc.trans (M.cπ.trans (M.πK.trans M.Kx))))
  have hγ := hk.trans (M.xk.trans (M.kY.trans M.Yγ))
  have hδ := hγ.trans (M.γN.trans M.Nδ)
  have hp := M.ωα.trans M.αρ
  have pos4 {a b c d : ℝ} (ha : M.ω < a) (hb : M.ω < b) (hf : M.ω < c) (hd : M.ω < d) :
      0 < (M.ω-a)*(M.ω-b)*(M.ω-c)*(M.ω-d) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr ha) (sub_neg.mpr hb)) (sub_neg.mpr hf))
      (sub_neg.mpr hd)
  exact mul_pos (mul_pos M.hp (pos4 M.ωr (hc.trans M.strictCS) (hk.trans (M.xk.trans M.kh))
    (hδ.trans (M.δq.trans M.ql)))) (mul_pos (M.lead_pos _ _)
      (pos4 hp (hc.trans M.cπ) hγ hδ))

namespace Tail
variable {M} {R : ℝ[X]} (h : M.Tail R)
include h

theorem split :
    ∃ L : Twin.Pair, ∀ t, R.eval (t+M.pivot) = M.fee true*L.val t := by
  have hr : 0 < R.eval M.pivot := by
    have hp := M.opening
    rw [h.reconstruction] at hp
    exact pos_of_mul_pos_right hp (sq_nonneg _)
  have ray : Early.Ray (taylor M.pivot R) := by
    constructor
    · simpa only [taylor_eval,zero_add] using hr
    intro t ht
    rw [taylor_eval]
    exact h.bound.nonneg _ (add_nonneg ht M.pivot_pos.le)
  have he := Origin.moved_top h.bound.degree M.pivot
  obtain ⟨L,hl⟩ := SPR.N8.Twin.two ((natDegree_taylor _ _).trans_le h.bound.degree)
    (he.trans_gt h.positive) ray
  refine ⟨L,fun t => ?_⟩
  rw [← taylor_eval,hl,he,h.top]
  rfl
end Tail

end
end SPR.N9.FreePin.Layout
