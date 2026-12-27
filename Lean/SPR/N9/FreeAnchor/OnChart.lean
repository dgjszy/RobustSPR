import SPR.N9.FreeAnchor.High

/-!
# Return from the fourth-row normalization to the original shifted root order
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def rootDiff (t : ℝ) := (t - C.r) * (t - C.s) - (t - C.c) * (t - C.ξ)
def increment := C.c + C.ξ - C.r - C.s

theorem ξs : C.ξ < C.s :=
  sub_lt_sub_right (C.ok.after false false 1 4
    (by decide) (by decide) (by decide) (by decide)) _

theorem cs : C.c < C.s :=
  sub_lt_sub_right (C.ok.mono 3 4 (by decide) (by decide) (by decide)) _

def fourthView : View := ⟨C,C.u,(C.ξs.trans C.su).le,C.ui.le⟩
def evenView : View := ⟨C,C.i,(C.ξs.trans (C.su.trans C.ui)).le,le_rfl⟩

theorem on_view (V : View) (t : ℝ) :
    V.diffRoot (V.coord t) = V.unit ^ 2 * V.C.rootDiff t := by
  unfold View.diffRoot View.r View.s View.c View.ξ View.coord rootDiff
  ring

theorem upper_fourth : 0 < C.rootDiff C.u := by
  have h := C.fourthView.diff_positive C.fourthView.at_w
  have hh : C.fourthView.coord C.u = 0 := C.fourthView.at_w
  rw [← hh,on_view,hh] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

theorem affine (t a : ℝ) :
    C.rootDiff t - C.rootDiff a = C.increment * (t - a) := by
  unfold rootDiff increment
  ring

theorem increment_pos : 0 < C.increment := by
  have hh : C.rootDiff C.s < 0 := by
    rw [rootDiff,sub_self,mul_zero,zero_sub]
    exact neg_neg_of_pos (mul_pos (sub_pos.mpr C.cs) (sub_pos.mpr C.ξs))
  have he := sub_pos.mpr (hh.trans C.upper_fourth)
  rw [C.affine] at he
  exact pos_of_mul_pos_left he (sub_nonneg.mpr C.su.le)

theorem rising : StrictMono C.rootDiff := by
  intro t a h
  rw [← sub_pos,C.affine]
  exact mul_pos C.increment_pos (sub_pos.mpr h)

end SPR.N9.FreePin.Layout
end
