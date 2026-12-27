import SPR.N9.Shift.Invert

/-!
# All signs and root orders in the reciprocal data

The common change of coordinates is applied to the true and weak
levels together. Its action on strict order has no endpoint exception.
-/

namespace SPR.N9.Shift

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b f : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {r : ℕ} {up : Bool}

open SPR.N8.View

private theorem reverse_order (R : Realization K b d) (e : Bool) (i : Fin 4) :
    (invert R).z e (early i) i < (invert R).z e (!early i) i := by
  have he : early i.rev = !early i := by fin_cases i <;> decide
  have h := band_order R.ref.stable R.ref (!e) i.rev
  rw [he,Bool.not_not] at h
  exact (inv_lt_inv₀ (root_pos _ _ _ _) (root_pos _ _ _ _)).mpr h

private theorem inv_parity {e : Bool} {i : ℕ} (hi : i ≤ 8)
    (he : i % 2 = e.toNat) : (9-i) % 2 = (!e).toNat := by
  cases e <;> simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false] at *
    <;> omega

theorem invert_valid (R : Realization K b d) (hz : d.chart.zero = false) (ht : d.chart.top) :
    (invert R).Valid := by
  have hlo : ((invert R).P false).natDegree ≤ 3 :=
    natDegree_reflect_le.trans (max_le le_rfl (low_degree R ht))
  have hhi : ((invert R).P true).natDegree ≤ 4 :=
    natDegree_reflect_le.trans (max_le le_rfl (evenAxis_degree_le R.ref.degree))
  have hd (e u) : ((invert R).A e u).natDegree ≤ 4 :=
    natDegree_reflect_le.trans (max_le le_rfl (edge_degree R.ref.stable (!e) u).le)
  have hn := R.degree8
  refine ⟨hlo,hhi,?_,hd,?_,?_,?_,?_,fun i hi hm ↦ inv_pos.mpr (invert_pos R hz i hi hm),
    invert_weak R hz ht,?_,?_,?_,reverse_order R,?_,?_,?_⟩
  · change 0 < ((evenAxis b).reflect 4).coeff 4
    rw [coeff_reflect,show revAt 4 4 = 0 by rfl,coeff_evenAxis,pow_zero,one_mul]
    exact R.positive_zero hz
  · intro e u
    rw [invert,coeff_reflect,show revAt 4 4 = 0 by rfl,coeff_zero_eq_eval_zero]
    exact edge_zero R.ref.stable _ _
  · intro e k
    rw [invert_width,coeff_reflect]
    exact width_nonneg _ _ _
  · intro e t hp
    have hh : (width K (!e)).natDegree ≤ 4 := (natDegree_sub_le _ _).trans (max_le
      (edge_degree R.ref.stable (!e) true).le (edge_degree R.ref.stable (!e) false).le)
    rw [invert_width,Windows.Data.inv_eval hh hp]
    exact mul_pos (pow_pos hp _) (width_pos R.ref _ (inv_pos.mpr hp))
  · intro u v
    apply Data.sheet_of_pos hlo hhi hd
    intro t hp
    have he := invert_eval R ht u v (inv_pos.mpr hp)
    rw [inv_inv] at he
    rw [he]
    exact mul_nonneg (pow_nonneg hp.le _)
      ((full_sheet R.ref v u).nonneg t⁻¹ (inv_pos.mpr hp).le)
  · intro e u i
    exact inv_pos.mpr (root_pos _ _ _ _)
  · intro e u i
    simp only [invert,reflected (edge_degree R.ref.stable _ _).le
      (root_pos R.ref.stable _ _ _),root_eval,mul_zero]
  · intro e u f v i j he
    have hi := invert_level e i
    have hj := invert_level f j
    exact (inv_lt_inv₀ (root_pos _ _ _ _) (root_pos _ _ _ _)).mpr
      (level_order R.ref.stable (!f) v (!e) u j.rev i.rev (by omega))
  · intro i j hi hj hk
    exact (inv_lt_inv₀ (invert_pos R hz i hi (by omega))
      (invert_pos R hz j (by omega) hk)).mpr (R.w_lt (by omega) (by omega) (by omega))
  · intro e u k i hi hm he hl
    have hk := invert_level e k
    exact (inv_lt_inv₀ (invert_pos R hz i hi hm) (root_pos _ _ _ _)).mpr
      (R.weak_after (!e) u k.rev (by omega) (by omega)
        (opposite R (!e) (9-i) (by omega) (by omega) (inv_parity hm he)))
  intro e u k i hi hm he hl
  have hk := invert_level e k
  exact (inv_lt_inv₀ (root_pos _ _ _ _) (invert_pos R hz i hi hm)).mpr
    (R.weak_before (!e) u k.rev (by omega) (by omega) (by omega)
      (opposite R (!e) (9-i) (by omega) (by omega) (inv_parity hm he)))

end SPR.N9.Shift

