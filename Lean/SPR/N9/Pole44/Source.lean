import SPR.N9.Pole44.Board
import SPR.N9.Pole44.Product
import SPR.N9.Pole44.Rates
import SPR.N9.Pole44.Sample

/-!
# A single common set of charges for either orientation
-/
namespace SPR.N9.Pole44
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8
namespace Chart
variable (C : Chart)

variable {L : SPR.N8.Twin.Pair} (H : C.Fact L)
include H

theorem normalized (t : ℝ) :
    C.scale true * (C.stage L H).S t = (C.S true false).eval t := by
  rw [H,Frame.S,← mul_assoc (C.scale true),← mul_assoc (C.scale true)]
  change C.scale true * (C.scale false / C.scale true) * _ * _ = _
  rw [mul_div_cancel₀ _ (C.sp true).ne',mul_assoc]
  rfl

theorem tight (h : C.row = 7) : (C.stage L H).Q.Tight :=
  (C.stage L H).tight ((C.roots h H).harmonic (C.product h (C.peak h L H) rfl))

omit H

def source (L : SPR.N8.Twin.Pair) (H : C.Fact L) : (C.stage L H).Source := by
  refine ⟨fun t => C.weight true*C.E.eval t,
    (differentiable_const _).mul C.E.differentiable,?_,?_,?_,?_⟩
  · intro x y hx hxy
    exact mul_le_mul_of_nonneg_left ((C.width true).mono hx.le hxy) (C.wt true).le
  · intro x y hx hxy
    change x * C.odd x ≤ y * C.odd y
    rw [C.odd_eq hx,C.odd_eq (hx.trans_le hxy)]
    exact mul_le_mul_of_nonneg_left ((C.width false).mono hx.le hxy) (C.cp true).le
  · intro t
    apply mul_left_cancel₀ (C.sp true).ne'
    rw [mul_add,C.normalized H]
    change _ = C.scale true * (C.place.E t - C.place.T t * C.place.H t)
    rw [← C.upperSheet,← C.identity,C.high]
    change _ + C.scale true * (C.fiveLayout.X t * (C.weight true * C.E.eval t)) = _
    linear_combination C.fiveLayout.X t * C.E.eval t * C.cancelE true
  intro t ht
  apply nonneg_of_mul_nonneg_right _ (C.sp true)
  rw [mul_sub,C.normalized H,sub_eq_add_neg]
  change 0 ≤ _ + -(C.scale true*(C.place.T t*C.odd t))
  rw [C.oddTerm ht]
  have hh := (C.sheet false false).nonneg t ht.le
  rw [C.opposite] at hh
  rw [← mul_assoc (C.scale false),← mul_assoc (C.scale false),C.cancelC] at hh
  exact hh
end Chart
end
end SPR.N9.Pole44
