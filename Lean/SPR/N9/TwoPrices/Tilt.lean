import SPR.N9.TwoPrices.Grow

/-!
# Compress four early factors to true-root coordinates
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

open Relocate
namespace Band
variable (C : Layout)

theorem core_pos : 0 < B C := left_pos (πv C)

def gain (t : ℝ) := 1 + 5*((t-C.v)*budget C)
def norm (t : ℝ) := 1 + (t-C.v)*low C

theorem gain_pos {t : ℝ} (ht : C.v < t) : 0 < gain C t :=
  add_pos one_pos (mul_pos (by norm_num) (mul_pos (sub_pos.mpr ht) (budget_pos C)))

theorem product {t : ℝ} (ht : C.v < t) (hs : small C t) :
    (grow C C.a t)^2 * (grow C C.b t)^2 * norm C t <
      (grow C C.r t*grow C C.s t)*(grow C C.ρ t*grow C C.π t)*
        (gain C t*grow C C.π t) := by
  have ha := growing C (av C) ht
  have hb := growing C (bv C) ht
  have hz := growing C (sv C) ht
  have hπ := growing C (πv C) ht
  calc
    _ = (grow C C.a t ^ 2 * grow C C.b t)*(grow C C.b t*norm C t) := by ring
    _ < (grow C C.a t ^ 2 * grow C C.b t)*(grow C C.s t*grow C C.π t) :=
      mul_lt_mul_of_pos_left (head C ht) (by positivity)
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right (early C ht hs) (mul_pos hz hπ).le using 1
      unfold gain
      ring

theorem vN : C.v < C.N := (vp C).trans C.pN

theorem Fv : 0 < (C.F true).eval C.v := by
  rw [C.Fplus]
  have hx := mul_pos (sub_pos.mpr (ρv C)) (sub_pos.mpr (πv C))
  exact mul_pos (C.lead_pos _ _) (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg hx (sub_neg.mpr C.vγ)) (sub_neg.mpr (vδ C)))

theorem Fprop (t : ℝ) :
    (C.F true).eval t = (C.F true).eval C.v *
      (grow C C.ρ t * grow C C.π t) * (fall C C.γ t * fall C C.δ t) := by
  rw [C.Fplus,C.Fplus]
  rw [← grow_eq C (ρv C) t,← grow_eq C (πv C) t,
    ← fall_eq C C.vγ t,← fall_eq C (vδ C) t]
  ring

end Band

end
end SPR.N9.TwoPrices
