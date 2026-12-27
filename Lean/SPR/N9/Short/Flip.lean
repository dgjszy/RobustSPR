import SPR.N9.Short.Data
import SPR.N9.Shift.Invert

/-!
# Choose the missing-top chart by a single physical reversal

Both orientations are obtained from the same zero-end interface. The sign
of the cubic is recovered at an actual pin, not assumed here.
-/

namespace SPR.N9.Short.Data

open Polynomial SPR.General.RadiusBound SPR.N8.View Bands Ratio

noncomputable def flip (D : Shift.Data) : Data :=
  ⟨fun e ↦ (D.P (!e)).reflect (if e then 3 else 4),
    fun e u ↦ (D.A (!e) u).reflect 4,
    fun i ↦ (D.w (9-i))⁻¹,fun e u i ↦ (D.z (!e) u i.rev)⁻¹⟩

theorem flip_width (D : Shift.Data) (e : Bool) :
    (flip D).W e = (D.W (!e)).reflect 4 := by
  simp [W,Shift.Data.W,flip,sub_eq_add_neg]

variable {D : Shift.Data} (h : D.Valid)

include h

theorem reverse (u v : Bool) {t : ℝ} (hp : 0 < t) :
    ((flip D).Q u v).eval t⁻¹ = t⁻¹ ^ 8 * (D.Q v u).eval t := by
  simp only [flip,Q,Shift.Data.Q,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,
    if_true,eval_add,eval_mul,eval_X,reflected h.hi hp,reflected h.lo hp,reflected (h.deg _ _) hp]
  field_simp
  ring

theorem sheet_flip (u v : Bool) : Sheet ((flip D).Q u v) 8 := by
  refine ⟨?_,extend_nonneg _ ?_⟩
  · have hp : ((flip D).P false).natDegree ≤ 4 :=
      natDegree_reflect_le.trans (max_le le_rfl h.hi)
    have ht : ((flip D).P true).natDegree ≤ 3 :=
      natDegree_reflect_le.trans (max_le le_rfl h.lo)
    have he (e u) : ((flip D).A e u).natDegree ≤ 4 :=
      natDegree_reflect_le.trans (max_le le_rfl (h.deg _ _))
    have hX : (X * (flip D).P true).natDegree ≤ 4 :=
      natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le ht)
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans (Nat.add_le_add hp (he _ _)))
      (natDegree_mul_le.trans (Nat.add_le_add hX (he _ _)))
  intro t hp
  have he := reverse h u v (inv_pos.mpr hp)
  rw [inv_inv] at he
  rw [he]
  exact mul_nonneg (pow_nonneg hp.le _) ((h.sheet v u).nonneg _ (inv_pos.mpr hp).le)

theorem hi_pos : 0 < (D.P true).eval 0 := by
  rw [h.hi_eval]
  simp only [zero_sub, mul_neg,neg_mul,neg_neg]
  exact mul_pos h.lead (mul_pos (mul_pos (mul_pos (h.wpos _ (by decide) (by decide))
    (h.wpos _ (by decide) (by decide))) (h.wpos _ (by decide) (by decide)))
    (h.wpos _ (by decide) (by decide)))

theorem initial (e u : Bool) : 0 < (D.A e u).eval 0 := by
  rw [h.edge_eval]
  simp only [zero_sub,mul_neg,neg_mul,neg_neg]
  exact mul_pos (h.top _ _) (mul_pos (mul_pos (mul_pos (h.zpos _ _ _) (h.zpos _ _ _))
    (h.zpos _ _ _)) (h.zpos _ _ _))

omit h in
private theorem parity {i : ℕ} (hi : i ≤ 8) {e : Bool} (he : i % 2 = e.toNat) :
    (9-i) % 2 = (!e).toNat := by
  cases e <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] at *
    <;> omega

theorem flip_valid : (flip D).Valid := by
  have hp (i : ℕ) (hi : 1 ≤ i) (hm : i ≤ 7) : 0 < D.w (9-i) :=
    h.wpos (9-i) (by omega) (by omega)
  refine ⟨natDegree_reflect_le.trans (max_le le_rfl h.hi),
    natDegree_reflect_le.trans (max_le le_rfl h.lo),?_,?_,
    fun e u ↦ natDegree_reflect_le.trans (max_le le_rfl (h.deg _ _)),?_,?_,?_,?_,
    sheet_flip h,fun i hi hm ↦ inv_pos.mpr (hp i hi hm),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 0 < ((D.P true).reflect 4).coeff 4
    rw [coeff_reflect,show revAt 4 4 = 0 by rfl,coeff_zero_eq_eval_zero]
    exact hi_pos h
  · change 0 < ((D.P true).reflect 4).eval 0
    rw [← coeff_zero_eq_eval_zero,coeff_reflect,show revAt 4 0 = 4 by rfl]
    exact h.lead
  · intro e u
    rw [flip,coeff_reflect,show revAt 4 4 = 0 by rfl,coeff_zero_eq_eval_zero]
    exact initial h _ _
  · intro e u
    rw [flip,← coeff_zero_eq_eval_zero,coeff_reflect,show revAt 4 0 = 4 by rfl]
    exact h.top _ _
  · intro e k
    rw [flip_width,coeff_reflect]
    exact h.widths _ _
  · intro e t ht
    have hd : (D.W (!e)).natDegree ≤ 4 :=
      (natDegree_sub_le _ _).trans (max_le (h.deg _ _) (h.deg _ _))
    rw [flip_width,Windows.Data.inv_eval hd ht]
    exact mul_pos (pow_pos ht _) (h.pos _ _ (inv_pos.mpr ht))
  · intro e i hi hm he
    have he' := h.weak (!e) (9-i) (by omega) (by omega) (parity (by omega) he)
    cases e <;> simp only [Bool.not_true,Bool.not_false] at he'
    · change ((D.P true).reflect 4).eval (D.w (9-i))⁻¹ = 0
      rw [reflected h.hi (hp i hi hm),he',mul_zero]
    change ((D.P false).reflect 3).eval (D.w (9-i))⁻¹ = 0
    rw [reflected h.lo (hp i hi hm),he',mul_zero]
  · intro e u i
    exact inv_pos.mpr (h.zpos _ _ _)
  · intro e u i
    rw [flip,reflected (h.deg _ _) (h.zpos _ _ _),h.root,mul_zero]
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
      (h.after (!e) u k.rev (9-i) (by omega) (by omega) (parity (by omega) he) (by omega))
  intro e u k i hi hm he hl
  have hk := Shift.invert_level e k
  exact (inv_lt_inv₀ (h.zpos _ _ _) (hp i hi hm)).mpr
    (h.before (!e) u k.rev (9-i) (by omega) (by omega) (parity (by omega) he) (by omega))

end SPR.N9.Short.Data


