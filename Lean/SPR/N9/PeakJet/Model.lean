import SPR.N9.PeakJet.Right

/-!
# The even gap controls the second logarithmic moment
-/
namespace SPR.N9.PeakJet
noncomputable section

open PeakCone SPR.N8.TailPeak

/-- H,R are the second and first weak even reciprocal distances. -/
structure Model extends Factors where
  R : ℝ
  H : ℝ
  G : ℝ
  δ : ℝ
  JR : J < R
  RC : R < C
  CH : C < H
  HI : H < I
  GP : a+e < G
  δp : 0 ≤ δ
  δl : δ ≤ l

namespace Model
variable (M : Model)

def gap := M.I-M.H+M.C-M.R
def p := M.a+M.e
def pace (i : Fin 5) := (m i : ℝ)+M.gap-M.p
def bend (i : Fin 5) :=
  (M.pace i ^ 2 - (M.R^2+M.H^2+M.p^2-M.C^2-M.I^2-(m i:ℝ)))/2

theorem gap_pos : 0 < M.gap := by unfold gap; linarith [M.HI,M.RC]
theorem gap_low : M.gap < M.a-1 := by
  unfold gap
  linarith [M.J1,M.JR,M.CH,M.IB,M.BA]

theorem second_bound (i : Fin 5) :
    M.bend i ≤ m i*(m i+1-2*(M.a+M.e))/2 + (m i-M.e)*M.gap := by
  have h1 := mul_nonneg (sub_nonneg.mpr M.RC.le) (sub_nonneg.mpr M.CH.le)
  have h2 := mul_nonneg (sub_nonneg.mpr (M.IB.trans M.BA).le) M.gap_pos.le
  unfold gap at h2
  unfold bend pace p gap
  linarith only [h1,h2]

def peak (r : Fin 5 → ℝ) (s : Fin 4 → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i) :
    Peak :=
  ⟨M.toParams,M.G,M.gap,M.δ,M.GP,M.gap_pos.le,M.gap_low.le,M.δp,M.δl,
    r,s,hr,hs,M.bend,M.second_bound,M.rate,M.curve,M.rate_pos,M.curve_pos⟩

end Model
end
end SPR.N9.PeakJet
