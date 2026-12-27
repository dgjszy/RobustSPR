import SPR.General.Recovery.Facing

/-!
# Exactly what n sufficiently low readings determine
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox n} {c d t : ℝ}

private theorem transfer {x y e o r : ℝ} (hn : 1 ≤ n) (ht : 0 < t)
    (he : Pick x e) (ho : Pick y o) (hr : 0 < r)
    (h : point J e o = C r * point K e o) : Accept K t x y ↔ Accept J t x y := by
  rw [accept_iff hn ht he ho,accept_iff hn ht he ho,h,Regular.even_scale,Regular.odd_scale,
    eval_mul,eval_C,eval_mul,eval_C,mul_left_comm x r,mul_left_comm y r,← mul_add,
    mul_pos_iff_of_pos_left hr]

private theorem both (hr : Region K t 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Accept K t x y := by
  intro a ha
  obtain ⟨he,ho⟩ := hr.pair ha
  rw [one_mul] at he
  exact add_pos (mul_pos hx he) (mul_pos hy ho)

private theorem neither (hr : Region K t 1) {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    ¬ Accept K t x y := by
  intro h
  have ha := K.contains_polynomial K.lower (fun i ↦ ⟨le_rfl,K.ordered i⟩)
  obtain ⟨he,ho⟩ := hr.pair ha
  rw [one_mul] at he
  exact (h _ ha).not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hx he.le)
    (mul_nonpos_of_nonpos_of_nonneg hy ho.le))

theorem Gains.low (h : Gains K J c d) (hn : 1 ≤ n) (ht : 0 < t) (hr : Region K t 1) :
    Same K J t := by
  have left {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0) : Accept K t x y ↔ Accept J t x y :=
    transfer hn ht (Or.inl ⟨hx,rfl⟩) (Or.inr ⟨hy,rfl⟩) h.first h.minus
  have right {x y : ℝ} (hx : x ≤ 0) (hy : 0 ≤ y) : Accept K t x y ↔ Accept J t x y :=
    transfer hn ht (Or.inr ⟨hx,rfl⟩) (Or.inl ⟨hy,rfl⟩) h.second h.plus
  have hr' : Region J t 1 :=
    ⟨(left zero_le_one le_rfl).mp hr.1,(right le_rfl zero_le_one).mp hr.2⟩
  intro x y
  rcases le_or_gt x 0 with hx | hx <;> rcases le_or_gt y 0 with hy | hy
  · exact iff_of_false (neither hr hx hy) (neither hr' hx hy)
  · exact right hx hy.le
  · exact left hx.le hy
  exact iff_of_true (both hr hx hy) (both hr' hx hy)

/-- At every order at least two, the n initial tests determine stability
and all further low tests, even if the endpoints are not recovered. -/
theorem low_sample (hn : 2 ≤ n) (hs : K.Stable) :
    ∃ t : Fin n → ℚ, (∀ i, 0 < t i) ∧ ∀ J : RawBox n,
      (∀ i, Same K J (t i)) ↔ J.Stable ∧ ∃ c d, Gains K J c d := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨t,ht,hf⟩ := initial K hn'
  refine ⟨t,fun i ↦ (hf i).1,fun J ↦ ⟨fun h ↦ ?_,?_⟩⟩
  · have hc (i : Fin n) : 0 < (t i : ℝ) ∧ Region K (t i) 1 :=
      ⟨by exact_mod_cast (hf i).1,(hf i).2⟩
    obtain ⟨c,d,hg⟩ := identify hn' hs ht hc h
    exact ⟨hg.stable hn hs,c,d,hg⟩
  rintro ⟨_,c,d,hg⟩ i
  exact hg.low hn' (by exact_mod_cast (hf i).1) (hf i).2

end
end SPR.General.Recovery
