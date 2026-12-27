import SPR.N8.Five.Signs

/-!
# Degree cancellation and the second root of a descending parabola
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial SPR.N8.Five
variable {n : ℕ} {x y z k : ℝ} {f : ℝ → ℝ}

theorem drop (hf : Form (n + 1) 0 f) : ∃ a, Form n a f := by
  obtain ⟨p,hp,hz,he⟩ := hf
  refine ⟨p.coeff n,p,?_,rfl,he⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases (show i = n + 1 ∨ n + 1 < i by omega) with rfl | h
  · exact hz
  exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)

theorem parabola (hf : Form 2 (-k) f) (hk : 0 < k) (hx : f x < 0)
    (hy : 0 < f y) (hz : 0 < f z) (h : x < y) (g : y ≤ z) :
    ∃ a b, x < a ∧ a < y ∧ z < b ∧ ∀ t, f t = k * (t - a) * (b - t) := by
  obtain ⟨a,ha,ha',he⟩ := hf.root h hx hy
  obtain ⟨l,hl,hv⟩ := Form.cut (n := 1) hf he
  have ht : ∀ t, f t = (t - a) * (-k * t + l 0) := by
    intro t
    rw [hv,hl.affine]
  refine ⟨a,l 0 / k,ha,ha',?_,fun t ↦ ?_⟩
  · rw [ht] at hz
    rw [lt_div_iff₀ hk]
    linarith only [pos_of_mul_pos_right hz (sub_pos.mpr (ha'.trans_le g)).le]
  rw [ht]
  field_simp
  ring

theorem factor₄ (hf : Form 4 k f) {w : ℝ}
    (hx : f x = 0) (hy : f y = 0) (hz : f z = 0) (hw : f w = 0)
    (h : x < y) (j : y < z) (l : z < w) :
    ∀ t, f t = k * ((t - x) * (t - y) * (t - z) * (t - w)) := by
  obtain ⟨a,⟨p,hp,rfl,he⟩,hs⟩ := Form.four (n := 0) hf hx hy hz hw h j l
  intro t
  rw [hs,he,eval_eq_sum_range' (show p.natDegree < 1 by omega)]
  simp
  ring

end
end SPR.N9.Quartet

