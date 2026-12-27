import SPR.N9.Separated.Mirror
import SPR.N9.Separated.Transport

/-!
# A symmetric normalization of the ten numerator coefficients

The scale weights make the five low entries survive unchanged. Reversal
then exchanges the two groups exactly, up to one positive scalar.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

def weight (s : ℝ) : Vec := ![1,1,1,1,1,s,s,s^3,s^3,s^5]

def balance (s : ℝ) (u : Vec) : Vec := fun i ↦ weight s i * u i

theorem weight_pos {s : ℝ} (hs : 0 < s) (i : Fin 10) : 0 < weight s i := by
  fin_cases i <;> norm_num [weight, hs, pow_pos hs]

theorem pair_scale (v u : Vec) (r t : ℝ) :
    pair v (fun i ↦ r * u i) t = r * pair v u t := by
  unfold pair E O
  ring

set_option maxHeartbeats 850000 in
-- Normalize the powers in all ten reflected components of the two vectors.
theorem balanced (u : Vec) (s : ℝ) :
    mirror (s^2) (balance s (reverse u)) = fun i ↦ s^5 * balance s u i := by
  have hv : mirror (s^2) (balance s (reverse u)) =
      ![s^5 * u 0,s^2 * (s^3 * u 1),s^2 * (s^3 * u 2),(s^2)^2 * (s * u 3),(s^2)^2 * (s * u 4),
        (s^2)^3 * (1 * u 5),(s^2)^3 * (1 * u 6),(s^2)^4 * (1 * u 7),(s^2)^4 * (1 * u 8),
        (s^2)^5 * (1 * u 9)] := rfl
  have hw : (fun i ↦ s^5 * balance s u i) =
      ![s^5 * (1 * u 0), s^5 * (1 * u 1), s^5 * (1 * u 2), s^5 * (1 * u 3), s^5 * (1 * u 4),
        s^5 * (s * u 5), s^5 * (s * u 6), s^5 * (s^3 * u 7), s^5 * (s^3 * u 8),
        s^5 * (s^5 * u 9)] := by funext i; fin_cases i <;> rfl
  rw [hv, hw]
  ring_nf

/-- The set of normalized candidates rejected in the low orientation. -/
def lost (K : RawBox 9) (s : ℝ) (u : Vec) : Prop :=
  ∃ v ∈ Icc K.lower K.upper, ∃ t : ℝ, 0 < t ∧
    pair (shrink (s^2) v) (balance s u) t < 0

theorem continuous_pair (v : Vec) (t : ℝ) :
    Continuous fun z : ℝ × Vec ↦ pair (shrink (z.1^2) v) (balance z.1 z.2) t := by
  simp only [pair,E,O,shrink,balance,weight,scale,Matrix.cons_val]
  fun_prop

theorem lost_open (K : RawBox 9) : IsOpen {z : ℝ × Vec | lost K z.1 z.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨s,u⟩ ⟨v,hv,t,ht,hp⟩
  have h : IsOpen {z : ℝ × Vec | pair (shrink (z.1^2) v) (balance z.1 z.2) t < 0} :=
    isOpen_lt (continuous_pair v t) continuous_const
  filter_upwards [h.mem_nhds (x := (s,u)) hp] with z hz
  exact ⟨v,hv,t,ht,hz⟩

theorem turn {s : ℝ} (hs : 0 < s) {u : Vec} (h : lost K.flip s (reverse u)) :
    lost K s u := by
  obtain ⟨v, hv, t, ht, he⟩ := h
  let z := 1 / (s^2 * t)
  have hz : 0 < z := by unfold z; positivity
  have h' := mirrored (sq_pos_of_pos hs) hz (reverse v) (balance s (reverse u))
  have hv' : reverse (reverse v) = v := by funext i; simp [reverse]
  have he' : 1 / (s^2 * z) = t := by unfold z; field_simp
  rw [hv', he', balanced, pair_scale] at h'
  have hm := reverse_mem hv
  rw [RawBox.flip_flip] at hm
  refine ⟨_,hm,z,hz,?_⟩
  apply neg_of_mul_neg_right _ (pow_pos hs 5).le
  rw [h']
  exact mul_neg_of_pos_of_neg (by positivity) he

end
end SPR.N9.Separated
