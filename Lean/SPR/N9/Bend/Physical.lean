import SPR.N9.Bend.Block
import SPR.N9.Bend.Change

/-!
# From two weak physical sheets to the normalized comparison
-/

namespace SPR.N9.Bend

noncomputable section


namespace Layout

variable (T : Layout)


def poly (e : Fin 5 → ℝ) (t : ℝ) := ∑ i, e i * t ^ (i : ℕ)
def e (u : Fin 5 → ℝ) (i : Fin 5) := -T.xx T.b * T.b ^ (i : ℕ) * u i
def f (u : Fin 5 → ℝ) (i : Fin 5) := T.b * T.cc T.b * T.b ^ (i : ℕ) * u i

theorem sum_E (u : Fin 5 → ℝ) (t : ℝ) :
    (∑ i, T.e u i * T.shape.E i t) = -T.xx (T.coord t) * poly u (T.coord t) := by
  rw [poly,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e,neg_mul,neg_mul,neg_mul,neg_mul, mul_left_comm (T.xx (T.coord t)),T.even]
  ring

theorem sum_F (u : Fin 5 → ℝ) (t : ℝ) :
    (∑ i, T.f u i * T.shape.F i t) = T.coord t * T.cc (T.coord t) * poly u (T.coord t) := by
  rw [poly,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [f,mul_left_comm (T.coord t * T.cc (T.coord t)),T.odd]
  ring

def sheet (u v : Fin 5 → ℝ) (t : ℝ) :=
  T.sq t + T.xx t * poly u t - t * T.cc t * poly v t

theorem read (u v : Fin 5 → ℝ) (t : ℝ) :
    T.sq T.b * T.shape.A t -
      ((∑ i, T.e u i * T.shape.E i t) + ∑ i, T.f v i * T.shape.F i t) =
    T.sheet u v (T.coord t) := by
  rw [← T.square,T.sum_E,T.sum_F,sheet]
  ring

/-- Both sheets are read on the original frequency axis. Either width may be zero. -/
theorem impossible (u v : Fin 5 → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ha : T.sheet u v T.a = 0) (hb : T.sheet u v T.b = 0)
    (hp : ∀ t, 0 < t → 0 ≤ T.sheet u v t)
    (hk : ∀ t, 0 < t → 0 ≤ T.sq t + T.xx t * poly u t) : False := by
  apply T.shape.block (T.sq T.b) (T.e u) (T.f v) T.sq_pos
  · exact fun i => mul_nonneg (mul_nonneg T.xx_neg.le (pow_nonneg T.bp.le _)) (hu i)
  · exact fun i => mul_nonneg
      (mul_nonneg (mul_nonneg T.bp.le T.cc_pos.le) (pow_nonneg T.bp.le _)) (hv i)
  · intro t ht
    rw [T.read]
    rcases ht with rfl|rfl
    · rwa [T.at_zero]
    rwa [T.at_y]
  · have hc : Continuous T.coord := by unfold coord; fun_prop
    have h₀ := hc.continuousAt (x := 0) |>.eventually
      (lt_mem_nhds (show 0 < T.coord 0 by rw [T.at_zero]; exact T.bp))
    filter_upwards [h₀] with t ht
    simp only [T.read,T.at_zero,hb]
    exact hp _ ht
  rw [T.sum_E,← T.square,neg_mul,neg_le_iff_add_nonneg]
  simpa only [add_comm] using hk _ T.other_pos

end Layout

end
end SPR.N9.Bend

