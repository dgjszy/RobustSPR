import SPR.N9.Limit.Location

/-!
# Strict separation, with only the lower even initial root at zero
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Run

variable (u : Run K b)

theorem z_eval (e v : Bool) (k : Fin 4) : (u.A e v).eval (u.z e v k) = 0 := by
  rw [u.shift_eval,z,sub_add_cancel,root_eval]

theorem z_nonneg (e v : Bool) (k : Fin 4) : 0 ≤ u.z e v k := by
  have h := (least u.base e (early k) k).trans (u.center_in e v k).1
  exact nonneg_of_le_add_left h

theorem lower_old (e : Bool) (k : Fin 4) :
    u.z e false k = root u.base.stable e false k - u.α := by
  symm
  apply u.center_unique
  · rw [A,lower_end,taylor_eval,sub_add_cancel,root_eval]
  rw [sub_add_cancel]
  have h := (band_order u.base.stable u.base e k).le
  unfold interval
  cases he : early k <;> rw [he] at h
  · exact ⟨le_rfl,h⟩
  exact ⟨h,le_rfl⟩

theorem z_zero : u.z false false 0 = 0 := by
  rw [u.lower_old]
  exact sub_self _

theorem band (e : Bool) (k : Fin 4) : u.z e (early k) k < u.z e (!early k) k := by
  have hn : u.z e false k ≠ u.z e true k := by
    intro he
    have hh := u.margin e (u.z_nonneg e false k)
    rw [u.z_eval,he,u.z_eval] at hh
    exact lt_irrefl _ hh
  have h := u.center_in e true k
  unfold interval at h
  cases he : early k
  · rw [he] at h
    apply lt_of_le_of_ne _ hn
    rw [u.lower_old]
    exact sub_le_iff_le_add.mpr h.1
  rw [he] at h
  apply lt_of_le_of_ne _ hn.symm
  change u.z e true k ≤ u.z e false k
  rw [u.lower_old]
  exact le_sub_iff_add_le.mpr h.2

theorem true_eo (v w : Bool) {i j : Fin 4} (h : i ≤ j) :
    u.z false v i < u.z true w j :=
  sub_lt_sub_right (before_odd u.Jstable v w h) _

theorem true_oe (w v : Bool) {i j : Fin 4} (h : i < j) :
    u.z true w i < u.z false v j :=
  sub_lt_sub_right (before_even u.Jstable w v h) _

theorem true_sep (e v w : Bool) {i j : Fin 4} (h : i < j) :
    u.z e v i < u.z e w j :=
  sub_lt_sub_right (separate u.Jstable e v w h) _

theorem selected_ne {i : Fin 10} (hi : 0 < u.t i) (e : Bool) :
    (u.A e (choice e (u.d.cell i))).eval (u.t i) ≠ 0 := by
  have hh := u.H_ne (u.tight i) (u.X_ne i)
  cases e
  · intro h
    have hz := u.tight i
    rw [S,spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X,h,mul_zero,zero_add] at hz
    exact mul_ne_zero (mul_ne_zero hi.ne' (u.C_ne i)) hh hz
  exact hh

theorem before {i : Fin 10} (hi : 0 < u.t i) (e : Bool) (k : Fin 4)
    (hs : u.d.source i < level e k) : u.t i < u.chosen i e k := by
  apply lt_of_le_of_ne (u.le_root i e k hs)
  intro h
  have hh := u.selected_ne hi e
  rw [h] at hh
  exact hh (u.z_eval _ _ _)

theorem after {i : Fin 10} (hi : 0 < u.t i) (e : Bool) (k : Fin 4)
    (hs : level e k ≤ u.d.source i) : u.chosen i e k < u.t i := by
  apply lt_of_le_of_ne (u.root_le i e k hs)
  intro h
  have hh := u.selected_ne hi e
  rw [← h] at hh
  exact hh (u.z_eval _ _ _)

end Run
end
end SPR.N9.Limit

