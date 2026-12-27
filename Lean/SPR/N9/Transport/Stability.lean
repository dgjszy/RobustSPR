import SPR.General.Loss.Interlacing
import SPR.N9.Bands.Slot

/-!
# Four closed even bands and four closed odd bands yield strict nonic stability
-/

namespace SPR.N9.Transport

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

private theorem split_four (p : ℝ[X]) (hd : p.natDegree ≤ 4) (hc : 0 < p.coeff 4)
    (e : Fin 4 → ℝ) (hm : StrictMono e) (he : ∀ i, p.eval (e i) = 0) :
    p = C (p.coeff 4) * ∏ i, (C (e i) - X) := by
  have hn : p ≠ 0 := by intro h; simp [h] at hc
  have ht := hd.antisymm (le_natDegree_of_ne_zero hc.ne')
  have h := factor_of_distinct_roots hn hd e hm.injective he
  rw [leadingCoeff,ht] at h
  refine h.trans (congrArg (C (p.coeff 4) * ·) ?_)
  rw [Fin.prod_univ_four,Fin.prod_univ_four]
  ring

theorem stable_of_bands {a : ℝ[X]} (ha : a.Monic) (hd : a.natDegree = 9)
    (ht : 0 < a.coeff 8) (e o : Fin 4 → ℝ)
    (hep : ∀ i, 0 < e i)
    (heo : ∀ i j, i ≤ j → e i < o j)
    (hoe : ∀ i j, i < j → o i < e j)
    (he : ∀ i, (evenAxis a).eval (e i) = 0)
    (ho : ∀ i, (oddAxis a).eval (o i) = 0) : IsHurwitz a := by
  have ha₉ : a.coeff 9 = 1 := by rw [← hd,coeff_natDegree,ha.leadingCoeff]
  have he₄ : 0 < (evenAxis a).coeff 4 := by norm_num [coeff_evenAxis,ht]
  have ho₄ : 0 < (oddAxis a).coeff 4 := by norm_num [coeff_oddAxis,ha₉]
  have hm : StrictMono e := fun i j hij ↦ (heo i i le_rfl).trans (hoe i j hij)
  have hn : StrictMono o := fun i j hij ↦ (hoe i j hij).trans (heo j j le_rfl)
  have heq := split_four _ (evenAxis_degree_le hd.le) he₄ e hm he
  have hoq := split_four _ (oddAxis_degree_le hd.le) ho₄ o hn ho
  have hs := odd_stable_of_interlacing (m := 3) e o he₄ ho₄ hep hm
    (fun i ↦ ⟨heo _ _ le_rfl,hoe _ _ Fin.castSucc_lt_succ⟩) (heo _ _ le_rfl)
  rwa [← heq,← hoq,assemble_axes] at hs

end
end SPR.N9.Transport

