import SPR.N9.Separated.Rows

/-!
# Returning a synthesis from the other orientation

Reversal exchanges the two axes. The dual scaling on the numerator is
needed because the odd product in the pairing includes a factor t.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

def mirror (h : ℝ) (v : Vec) : Vec :=
  ![v 9,h * v 8,h * v 7,h^2 * v 6,h^2 * v 5,h^3 * v 4,h^3 * v 3,h^4 * v 2,h^4 * v 1,h^5 * v 0]

theorem reverse_mem {v : Vec} (hv : v ∈ Icc K.lower K.upper) :
    reverse v ∈ Icc K.flip.lower K.flip.upper :=
  ⟨fun i ↦ hv.1 i.rev, fun i ↦ hv.2 i.rev⟩

private theorem denominator {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (v : Vec) :
    E (shrink h v) t = h^2 * t^4 * O (shrink h (reverse v)) (1 / (h * t)) ∧
    O (shrink h v) t = h^2 * t^4 * E (shrink h (reverse v)) (1 / (h * t)) := by
  have he : E (shrink h v) t =
      v 0 - v 2 * t + v 4 * t^2 - h * v 6 * t^3 + h^2 * v 8 * t^4 := by
    simp only [E,shrink,scale,Matrix.cons_val]
    ring
  have ho : O (shrink h v) t =
      v 1 - v 3 * t + v 5 * t^2 - h * v 7 * t^3 + h^2 * v 9 * t^4 := by
    simp only [O,shrink,scale,Matrix.cons_val]
    ring
  rw [he,ho]
  change _ = h^2 * t^4 * (1 * v 8 - 1 * v 6 * (1 / (h * t)) + 1 * v 4 * (1 / (h * t))^2 -
      h * v 2 * (1 / (h * t))^3 + h^2 * v 0 * (1 / (h * t))^4) ∧
    _ = h^2 * t^4 * (1 * v 9 - 1 * v 7 * (1 / (h * t)) + 1 * v 5 * (1 / (h * t))^2 -
      h * v 3 * (1 / (h * t))^3 + h^2 * v 1 * (1 / (h * t))^4)
  constructor <;> field_simp <;> ring

private theorem dual {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (v : Vec) :
    E (mirror h v) t = h^4 * t^4 * O v (1 / (h * t)) ∧
    O (mirror h v) t = h^5 * t^4 * E v (1 / (h * t)) := by
  change v 9 - h * v 7 * t + h^2 * v 5 * t^2 - h^3 * v 3 * t^3 + h^4 * v 1 * t^4 = _ ∧
    h * v 8 - h^2 * v 6 * t + h^3 * v 4 * t^2 - h^4 * v 2 * t^3 + h^5 * v 0 * t^4 = _
  unfold E O
  constructor <;> field_simp <;> ring

theorem mirrored {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (v b : Vec) :
    pair (shrink h v) (mirror h b) t =
      h^7 * t^9 * pair (shrink h (reverse v)) b (1 / (h * t)) := by
  unfold pair
  rw [(denominator hh ht v).1, (denominator hh ht v).2, (dual hh ht b).1, (dual hh ht b).2]
  field_simp
  ring

theorem Works.zero {h : ℝ} {b : Vec} (hB : Works K h b) : 0 < b 0 := by
  have hh := hB.2 K.lower ⟨le_rfl,K.ordered⟩ 0 le_rfl
  have e (v : Vec) : pair (shrink h v) b 0 = b 0 * v 0 := by
    simp [pair,E,shrink,scale]
  rw [e] at hh
  exact pos_of_mul_pos_left hh (K.positive 0).le

theorem Works.flip {h : ℝ} {b : Vec} (hB : Works K.flip h b) (hh : 0 < h) :
    Works K h (mirror h b) := by
  refine ⟨show 0 < h^5 * b 0 from mul_pos (pow_pos hh _) hB.zero, fun v hv t ht ↦ ?_⟩
  rcases ht.eq_or_lt with he | hp
  · subst t
    have h₀ : 0 < v 0 := (K.positive _).trans_le (hv.1 _)
    simpa [pair,E,shrink,scale,mirror] using mul_pos hB.1 h₀
  rw [mirrored hh hp]
  exact mul_pos (mul_pos (pow_pos hh _) (pow_pos hp _))
    (hB.2 _ (reverse_mem hv) _ (by positivity))

end
end SPR.N9.Separated
