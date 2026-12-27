import SPR.General.Recovery.Region

/-!
# Comparing corner gains before and after the first crossing
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox n} {u t : ℝ}

private theorem picks (hr : Region K t 1) (hu : u = 1 ∨ u = -1) :
    Pick (u * (oddAxis (point K (-u) u)).eval t) (-u) ∧
      Pick (-(u * (evenAxis (point K (-u) u)).eval t)) u := by
  have hu' : |u| ≤ 1 := by rcases hu with rfl | rfl <;> norm_num
  obtain ⟨he,ho⟩ := hr.pair (point_mem K (e := -u) (by rwa [abs_neg]) hu')
  rcases hu with rfl | rfl
  · exact ⟨Or.inl ⟨by simpa only [one_mul] using ho.le,rfl⟩,Or.inr ⟨neg_nonpos.mpr he.le,rfl⟩⟩
  simp only [one_mul,neg_mul,neg_neg] at he ho ⊢
  exact ⟨Or.inr ⟨neg_nonpos.mpr ho.le,rfl⟩,Or.inl ⟨he.le,rfl⟩⟩

/-- At n low readings the two facing corners are identified, each
up to its own positive scale. -/
theorem facing (hn : 1 ≤ n) (hs : K.Stable) {x : Fin n → ℝ}
    (hx : Function.Injective x) (hp : ∀ i, 0 < x i ∧ Region K (x i) 1)
    (h : ∀ i, Same K J (x i)) (hu : u = 1 ∨ u = -1) :
    ∃ c : ℝ, 0 < c ∧ point J (-u) u = C c * point K (-u) u := by
  have hv : |u| ≤ 1 := by rcases hu with rfl | rfl <;> norm_num
  have hu' : u ≠ 0 := by rcases hu with rfl | rfl <;> norm_num
  have hm (L : RawBox n) := point_mem L (e := -u) (by rwa [abs_neg]) hv
  apply ray hn hs (hm K) (hm J) hx
  exact fun i ↦ flat hn (hp i).1 (h i) hu' (picks (hp i).2 hu)
    (picks ((hp i).2.move (h i)) hu)

private theorem cross_pick (hr : Region K t (-1)) :
    Pick (1 * (oddAxis (point K (-1) (-1))).eval t) (-1) ∧
      Pick (-(1 * (evenAxis (point K (-1) (-1))).eval t)) (-1) := by
  obtain ⟨he,ho⟩ := hr.pair (point_mem K (e := -1) (o := -1) (by norm_num) (by norm_num))
  simp only [one_mul,neg_mul] at he ⊢
  exact ⟨Or.inl ⟨ho.le,rfl⟩,Or.inl ⟨he.le,rfl⟩⟩

private theorem even (hn : 1 ≤ n) (L : RawBox n) (t : ℝ) :
    (evenAxis (point L (-1) (-1))).eval t = (evenAxis (point L (-1) 1)).eval t := by
  change (axisPoly 0 _).eval t = (axisPoly 0 _).eval t
  rw [point_eval hn (by decide),point_eval hn (by decide)]
  simp

private theorem odd (hn : 1 ≤ n) (L : RawBox n) (t : ℝ) :
    (oddAxis (point L (-1) (-1))).eval t = (oddAxis (point L 1 (-1))).eval t := by
  change (axisPoly 1 _).eval t = (axisPoly 1 _).eval t
  rw [point_eval hn (by decide),point_eval hn (by decide)]
  simp

/-- After the first crossing a different corner exposes the relative
scale. Neither width nor stability is needed for the comparison box. -/
theorem align (hn : 1 ≤ n) (ht : 0 < t) (hr : Region K t (-1))
    (h : Same K J t) {c d : ℝ}
    (hl : point J (-1) 1 = C c * point K (-1) 1)
    (hu : point J 1 (-1) = C d * point K 1 (-1)) : c = d := by
  have hz := flat hn ht h one_ne_zero (cross_pick hr) (cross_pick (hr.move h))
  rw [even hn J,odd hn J,hl,hu,Regular.even_scale,Regular.odd_scale,eval_mul,eval_C,
    eval_mul,eval_C,← even hn K,← odd hn K] at hz
  obtain ⟨he,ho⟩ := hr.pair (point_mem K (e := -1) (o := -1) (by norm_num) (by norm_num))
  apply mul_left_cancel₀ (mul_ne_zero (right_ne_zero_of_mul he.ne') ho.ne')
  linear_combination hz

end
end SPR.General.Recovery
