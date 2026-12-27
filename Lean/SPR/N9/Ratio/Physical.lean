import SPR.N9.Ratio.Bounds
import SPR.N9.Ratio.Mark

/-!
# Growth bounds on the physical nonic axes

The even width has degree at most four, the odd width at most three.
The degree drop of the weak numerator is recorded independently.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {x y : ℝ}

namespace Ratio

theorem face_sheet (h : Reference K b) (u v : Bool) {m : ℕ}
    (hd : 4 + (block b false).natDegree ≤ m)
    (ht : 4 + (block b true).natDegree ≤ m) :
    Sheet (face K b false u v) m := by
  constructor
  · unfold face
    apply natDegree_add_le_of_degree_le
    · apply natDegree_mul_le.trans
      rw [edge_degree h.stable,add_comm]
      exact hd
    · apply natDegree_mul_le.trans
      rw [edge_degree h.stable,add_comm]
      exact ht
  · intro t he
    have ha := member_mem K false u v
    conv_rhs => arg 1; rw [← Real.sq_sqrt he]
    rw [face_real]
    exact pairing_nonneg (h.stable _ ha) (h.weak _ ha) _

theorem full_sheet (h : Reference K b) (u v : Bool) :
    Sheet (face K b false u v) 9 := by
  apply face_sheet h
  · have hd : (block b false).natDegree ≤ 4 := evenAxis_degree_le h.degree
    omega
  · have ht := block_degree h true (top := false) (by simp)
    omega

theorem short_sheet (h : Reference K b) (u v : Bool) (he : b.coeff 9 = 0) :
    Sheet (face K b false u v) 8 := by
  apply face_sheet h
  · have hd : (block b false).natDegree ≤ 4 := evenAxis_degree_le h.degree
    omega
  · have ht := block_degree h true (top := true) (fun _ ↦ he)
    simp only [Bool.toNat_true] at ht
    omega

theorem width_pos (h : Reference K b) (odd : Bool) (hx : 0 < x) :
    0 < (width K odd).eval x := by
  rw [width,eval_sub]
  exact sub_pos.mpr (h.edge_lt odd hx)

theorem width_growth (h : Reference K b) (odd : Bool) (hx : 0 < x) (hxy : x < y) :
    0 ≤ growth x y (width K odd) ∧
      growth x y (width K odd) ≤ (if odd then 3 else 4) * step x y 0 := by
  have hd : (width K odd).natDegree ≤ (if odd then 3 else 4) := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [width_coeff,dif_neg]
    cases odd <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.toNat_false,
      Bool.toNat_true] at * <;> omega
  simpa only [apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_ofNat] using
    coeff_bounds (width_nonneg K odd) hd hx hxy (width_pos h odd hx)

theorem edge_growth (hs : K.Stable) (odd u : Bool)
    (hx : (edge K odd u).eval x ≠ 0) (hy : (edge K odd u).eval y ≠ 0) :
    growth x y (edge K odd u) =
      step x y (root hs odd u 0) + step x y (root hs odd u 1) +
      step x y (root hs odd u 2) + step x y (root hs odd u 3) :=
  four_growth (root_order hs odd u (by decide : (0 : Fin 4) < 1))
    (root_order hs odd u (by decide : (1 : Fin 4) < 2))
    (root_order hs odd u (by decide : (2 : Fin 4) < 3))
    (edge_degree hs _ _).le (root_eval hs _ _ _) (root_eval hs _ _ _)
    (root_eval hs _ _ _) (root_eval hs _ _ _) hx hy

end Ratio
end SPR.N9

