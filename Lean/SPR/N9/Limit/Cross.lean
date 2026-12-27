import SPR.N9.Limit.Octet
import SPR.N9.Limit.Measure

/-!
# Signs of the opposite weak channel at each limiting true root
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Run

variable (u : Run K b)

theorem across (e v m : Bool) (i : Fin 4) :
    Signed (e == early i) ((u.A (!e) m).eval (u.z e v i)) := by
  rw [u.shift_eval,z,sub_add_cancel]
  exact cross_sign u.Jstable e v m i

theorem wX (v : Bool) (i : Fin 4) :
    Signed (early i) ((u.P false).eval (u.z true v i)) := by
  let y := u.z true v i
  have hy : 0 < y :=
    (u.z_nonneg false false i).trans_lt (u.true_eo false v le_rfl)
  have ha : Signed (early i) ((u.A false false).eval y) := by
    simpa using u.across true v false i
  have he : (u.S false v).eval y = (u.A false false).eval y * (u.P false).eval y := by
    have hz : (u.A true v).eval y = 0 := u.z_eval _ _ _
    rw [S,spectrum,eval_add,eval_mul,eval_mul,hz,mul_zero,add_zero,mul_comm]
    rfl
  apply ha.of_product
  rw [← he]
  apply lt_of_le_of_ne (u.nonneg_S _ _ _ hy.le)
  intro hz
  exact mul_ne_zero ha.ne (u.axis_ne hy hz.symm).1 (he.symm.trans hz.symm)

theorem wC (v : Bool) (i : Fin 4) :
    Signed (!early i) ((u.P true).eval (u.z false v i)) := by
  let y := u.z false v i
  have ha : Signed (!early i) ((u.A true false).eval y) := by
    simpa using u.across false v false i
  rcases (u.z_nonneg false v i).eq_or_lt with hz|hy
  · rw [← hz]
    change 0 = y at hz
    rw [← hz] at ha
    rw [sign_unique ha (show Signed true _ from u.odd_pos false)]
    exact u.c_pos
  have he : (u.S v false).eval y = y * ((u.A true false).eval y * (u.P true).eval y) := by
    have hz : (u.A false v).eval y = 0 := u.z_eval _ _ _
    rw [S,spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X,hz,mul_zero,zero_add,
      mul_assoc,mul_comm ((oddAxis u.weak).eval y)]
    rfl
  have hp : 0 < (u.S v false).eval y := by
    apply lt_of_le_of_ne (u.nonneg_S _ _ _ hy.le)
    intro hz
    exact mul_ne_zero hy.ne' (mul_ne_zero ha.ne (u.axis_ne hy hz.symm).2)
      (he.symm.trans hz.symm)
  rw [he] at hp
  exact ha.of_product (pos_of_mul_pos_right hp hy.le)

theorem sorted_w (h : u.Wide) (e : Bool) :
    StrictMono (fun i ↦ u.w (level e i)) := by
  intro i j hij
  apply u.wm h
  · unfold level; omega
  · unfold level; omega
  cases e <;> simp [level] <;> omega

theorem w_factor (h : u.Wide) (e : Bool) :
    u.P e = C ((u.P e).coeff 4) * ∏ i, (X - C (u.w (level e i))) := by
  have hp := u.wlead h e
  have hn : u.P e ≠ 0 := by intro he; simp [he] at hp
  have hd := (u.degree e).antisymm (le_natDegree_of_ne_zero hp.ne')
  have hf := factor_of_distinct_roots hn (u.degree e) (fun i ↦ u.w (level e i))
    (u.sorted_w h e).injective (u.wzero h e)
  rwa [leadingCoeff,hd] at hf

end Run
end
end SPR.N9.Limit

