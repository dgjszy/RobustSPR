import SPR.N9.Middle.Inverse
import SPR.N9.Middle.Positive

/-!
# Selection of a common scale and a common price row
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Middle
variable (P : Data)

structure Window (n d T : ℝ) : Prop where
  np : 0 < n
  dp : 0 < d
  eq : T * d = P.h * n
  one : 1 ≤ T
  span : P.Span T
  pass : Pass P.x P.mB P.mU P.mM P.mR n d

theorem Ridge.mWindow {P : Data} (g : P.Ridge) : ∃ n d T, P.Window n d T := by
  by_cases h : P.mM ≤ 1 / 2
  · refine ⟨2,1,2 * P.h,by norm_num,one_pos,by ring,by linarith only [g.high],
      ⟨by linarith only [P.hp],le_rfl,?_⟩,g.region.first h⟩
    unfold mM at h
    linarith only [h]
  have he : P.h ≤ 1 / P.μ := (le_div_iff₀ P.mp).mpr P.mM1.le
  refine ⟨1,P.mM,1 / P.μ,one_pos,P.mMp,?_,(one_le_div P.mp).mpr P.m1.le,
    ⟨he,?_,(one_div_mul_cancel P.mp.ne').le⟩,g.region.last (le_of_not_ge h)⟩
  · rw [mM]
    have hm := P.mp
    field_simp
  · rw [div_le_iff₀ P.mp]
    unfold mM at h
    linarith only [h]

/-- Lowering the same Z also raises C-Z. -/
theorem Ridge.mGap {P : Data} (g : P.Ridge) {R : ℝ} (hz : P.mZ R ≤ P.quietZ P.Y) :
    P.Gap (P.mZ R) (P.mC R) :=
  P.affine_gap P.bp (hz.trans (g.quiet_gap g.toll_le).low) (g.quiet_line g.toll_le).le

def mLeft (l : Bool) := if l then P.b else 0

theorem Ridge.mCheap {P : Data} (g : P.Ridge) {R : ℝ} (h : P.Span R)
    (hz : P.mZ R ≤ P.quietZ P.Y) :
    ∃ l, P.cheap P.factor3 (P.mLeft l) (P.mZ R) (P.mC R) := by
  have hp := g.mZ_pos h
  have hh := g.mGap hz
  rcases g.ends P.bound3 (P.ra.trans P.ab).le with hl|hl
  · exact ⟨false,hh.price hp le_rfl hl⟩
  exact ⟨true,hh.price hp P.bp.le hl⟩

end
end SPR.N9.Plane.Data
