import SPR.N9.Normal.Data
import SPR.N9.Shift.Invert

/-!
# Reversal of regular marked data

The four physical axes are all reversed as quartics. In particular
the inverted odd width need not have degree at most three.
-/

namespace SPR.N9.Normal

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {r : ℕ} {up : Bool}

namespace Data

open SPR.N8.View

noncomputable def flip (D : Data) : Data :=
  ⟨fun e ↦ (D.P (!e)).reflect 4,fun e u ↦ (D.A (!e) u).reflect 4,
    fun i ↦ (D.w (9-i))⁻¹, fun e u i ↦ (D.z (!e) u i.rev)⁻¹⟩

theorem flip_width (D : Data) (e : Bool) : D.flip.W e = (D.W (!e)).reflect 4 := by
  simp [W,flip,sub_eq_add_neg]

variable {D : Data} (h : D.Valid)

include h

theorem Valid.reverse (u v : Bool) {t : ℝ} (hp : 0 < t) :
    (D.flip.Q u v).eval t⁻¹ = t⁻¹ ^ 9 * (D.Q v u).eval t := by
  simp only [flip,Q,Bool.not_false,Bool.not_true,eval_add,eval_mul,eval_X,
    reflected (h.deg _) hp,reflected (h.edge _ _) hp]
  field_simp
  ring

theorem Valid.sheet_flip (u v : Bool) : Sheet (D.flip.Q u v) 9 := by
  refine ⟨?_,extend_nonneg _ ?_⟩
  · have hp (e) : (D.flip.P e).natDegree ≤ 4 :=
      natDegree_reflect_le.trans (max_le le_rfl (h.deg _))
    have he (e u) : (D.flip.A e u).natDegree ≤ 4 :=
      natDegree_reflect_le.trans (max_le le_rfl (h.edge _ _))
    have hX : (X * D.flip.P true).natDegree ≤ 5 :=
      natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le (hp true))
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans ((Nat.add_le_add (hp _) (he _ _)).trans (by decide)))
      (natDegree_mul_le.trans (Nat.add_le_add hX (he _ _)))
  intro t hp
  have he := h.reverse u v (inv_pos.mpr hp)
  rw [inv_inv] at he
  rw [he]
  exact mul_nonneg (pow_nonneg hp.le _) ((h.sheet v u).nonneg _ (inv_pos.mpr hp).le)

omit h in
private theorem parity {i : ℕ} (hi : i ≤ 8) {e : Bool} (he : i % 2 = e.toNat) :
    (9-i) % 2 = (!e).toNat := by
  cases e <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] at *
    <;> omega

theorem Valid.flip : D.flip.Valid := by
  have hp (i : ℕ) (hi : 1 ≤ i) (hm : i ≤ 8) : 0 < D.w (9-i) :=
    h.wpos (9-i) (by omega) (by omega)
  refine ⟨fun e ↦ natDegree_reflect_le.trans (max_le le_rfl (h.deg _)),?_,?_,
    fun e u ↦ natDegree_reflect_le.trans (max_le le_rfl (h.edge _ _)),?_,?_,?_,?_,
    h.sheet_flip,fun i hi hm ↦ inv_pos.mpr (hp i hi hm),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e
    rw [Data.flip,coeff_reflect,show revAt 4 4 = 0 by rfl,coeff_zero_eq_eval_zero]
    exact h.start _
  · intro e
    rw [Data.flip,← coeff_zero_eq_eval_zero,coeff_reflect,show revAt 4 0 = 4 by rfl]
    exact h.lead _
  · intro e u
    rw [Data.flip,coeff_reflect,show revAt 4 4 = 0 by rfl,coeff_zero_eq_eval_zero]
    exact h.initial _ _
  · intro e u
    rw [Data.flip,← coeff_zero_eq_eval_zero,coeff_reflect,show revAt 4 0 = 4 by rfl]
    exact h.top _ _
  · intro e k
    rw [flip_width,coeff_reflect]
    exact h.widths _ _
  · intro e t ht
    have hd : (D.W (!e)).natDegree ≤ 4 :=
      (natDegree_sub_le _ _).trans (max_le (h.edge _ _) (h.edge _ _))
    rw [flip_width,Windows.Data.inv_eval hd ht]
    exact mul_pos (pow_pos ht _) (h.pos _ _ (inv_pos.mpr ht))
  · intro e i hi hm he
    rw [Data.flip,reflected (h.deg _) (hp i hi hm),
      h.weak (!e) (9-i) (by omega) (by omega) (parity hm he),mul_zero]
  · intro e u i
    exact inv_pos.mpr (h.zpos _ _ _)
  · intro e u i
    rw [Data.flip,reflected (h.edge _ _) (h.zpos _ _ _),h.root,mul_zero]
  · intro e u f v i j he
    have hi := Shift.invert_level e i
    have hj := Shift.invert_level f j
    exact (inv_lt_inv₀ (h.zpos _ _ _) (h.zpos _ _ _)).mpr
      (h.bands (!f) v (!e) u j.rev i.rev (by omega))
  · intro e i
    have he : early i.rev = !early i := by fin_cases i <;> decide
    have hh := h.order (!e) i.rev
    rw [he,Bool.not_not] at hh
    exact (inv_lt_inv₀ (h.zpos _ _ _) (h.zpos _ _ _)).mpr hh
  · intro i j hi hj hk
    exact (inv_lt_inv₀ (hp i hi (by omega)) (hp j (by omega) hk)).mpr
      (h.mono (9-j) (9-i) (by omega) (by omega) (by omega))
  · intro e u k i hi hm he hl
    have hk := Shift.invert_level e k
    exact (inv_lt_inv₀ (hp i hi hm) (h.zpos _ _ _)).mpr
      (h.after (!e) u k.rev (9-i) (by omega) (by omega) (parity hm he) (by omega))
  intro e u k i hi hm he hl
  have hk := Shift.invert_level e k
  exact (inv_lt_inv₀ (h.zpos _ _ _) (hp i hi hm)).mpr
    (h.before (!e) u k.rev (9-i) (by omega) (by omega) (parity hm he) (by omega))

end Data
end SPR.N9.Normal

