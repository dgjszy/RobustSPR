import SPR.N9.Minor.Interpret

/-!
# From the nonnegative orthant to a physical pair of odd contacts
-/

namespace SPR.N9.Minor

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

/-- The coordinates are the inverse distances from the second 3 to both
marks 4 and the mark 8. The displacement from the first 2 to the first 3 is one. -/
structure Site where
  x : ℝ
  y : ℝ
  z : ℝ
  e : ℝ
  xy : y < x
  yz : z < y
  zp : 0 < z
  ep : 0 < e

namespace Site

variable (L : Site)

theorem yp : 0 < L.y := L.zp.trans L.yz
theorem xp : 0 < L.x := L.yp.trans L.xy

def arg : ℕ → ℝ
  | 0 => L.x - L.y
  | 1 => L.y - L.z
  | 2 => L.z
  | _ => L.e

theorem nonneg (i : ℕ) : 0 ≤ L.arg i := by
  match i with
  | 0 => exact sub_nonneg.mpr L.xy.le
  | 1 => exact sub_nonneg.mpr L.yz.le
  | 2 => exact L.zp.le
  | _+3 => exact L.ep.le

def take (g : Advice) (i : ℕ) :=
  L.e ^ 3 * weight (L.x - L.y) (L.y - L.z) L.z L.e (g.item i)

theorem valid (g : Advice) (i : ℕ) : 0 ≤ L.take g i := by
  apply mul_nonneg (pow_nonneg L.ep.le _)
  have h := sub_pos.mpr L.xy
  have k := sub_pos.mpr L.yz
  have u := L.zp
  have v := L.ep
  induction g.item i with
  | nil => simp [weight,N]
  | cons a w ih =>
    obtain ⟨j,m⟩ := a
    rw [weight]
    exact add_nonneg (by unfold N; positivity) ih

theorem price_entry {s t m i j : ℕ} {g : Advice} (hw : approved s t m g = true)
    (hi : i < 5) (hj : j < 5) (he : i ≤ j) :
    0 ≤ residual s t m i j g.scale L.x L.y L.z L.e (L.take g) := by
  simp only [approved,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,decide_eq_true_eq] at hw
  have ha := (hw.2 i hi j hj).resolve_left (not_lt_of_ge he)
  unfold test at ha
  have hr := Radix.sound ha L.arg L.nonneg
  rw [evResidual] at hr
  simp only [evWeight,value,Site.arg,sub_add_cancel,
    show L.x - L.y + (L.y - L.z) + L.z = L.x by ring] at hr
  exact hr
end Site
end
end SPR.N9.Minor

