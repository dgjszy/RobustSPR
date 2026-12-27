import SPR.N9.FourValues.ReadWidth
import SPR.N9.FourValues.Orientation

/-!
# Four contacts on one side and three on the other

Fix the readings τ,a,b,m. All four use H₁. The reconstruction uses
neither H₀ nor the weak roots. Its three lower readings determine the
five ordinary coefficients of H₁−H₀, also for the reciprocal chart.
-/
namespace SPR.N9.SixValues.Rows
noncomputable section
open Polynomial Shift FourValues

variable {D : Data} (R : Rows D)

def anchorM := Sum.elim (fun z => Site.mark z) (fun z => Site.mark z) R.middle

def anchors : Fin 4 → Site D :=
  ![Site.mark R.first,Site.mark R.second,Site.mark R.third,R.anchorM]

theorem anchor_time : R.anchorM.t = R.m.t := by
  unfold anchorM m
  cases R.middle <;> rfl

theorem upper_only (i : Fin 4) : choice false (R.anchors i).cell = true := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  change choice false R.anchorM.cell = true
  unfold anchorM
  cases R.middle <;> exact (show choice false 6 = true from by decide)

theorem increasing : StrictMono (fun i => (R.anchors i).t) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact R.τa
  · exact R.ab
  · exact R.bw.trans (R.wv.trans (R.vx.trans (R.xm.trans_eq R.anchor_time.symm)))

def jw := Site.readWidth R.anchors R.fourth
def jv := Site.readWidth R.anchors R.fifth
def jq := Site.readWidth R.anchors R.last

theorem read_w : R.jw = Jet.atPoly (D.W false) R.w.t := by
  apply Site.readWidth_eq _ R.ok R.pos R.increasing R.fourth
  rcases R.branch with h | h <;> rw [h] <;> rfl

theorem read_v : R.jv = Jet.atPoly (D.W false) R.v.t :=
  Site.readWidth_eq _ R.ok R.pos R.increasing R.fifth rfl

theorem read_q : R.jq = Jet.atPoly (D.W false) R.q.t :=
  Site.readWidth_eq _ R.ok R.pos R.increasing R.last rfl

theorem vq : R.v.t < R.q.t := R.vx.trans (R.xm.trans R.mq)

theorem width_deg (h : D.Valid) : (D.W false).natDegree ≤ 4 :=
  (natDegree_sub_le _ _).trans (max_le (h.deg _ _) (h.deg _ _))

def reconstructed := Jet.build R.jw R.jv R.jq

/-- Recover all five true coefficients on the same chart. -/
theorem coefficients : R.reconstructed =
    ⟨(D.W false).coeff 4,(D.W false).coeff 3,(D.W false).coeff 2,
      (D.W false).coeff 1,(D.W false).coeff 0⟩ := by
  rw [reconstructed,R.read_w,R.read_v,R.read_q]
  exact Jet.restore (width_deg R.ok) R.wv R.vq

theorem positive_width :
    0 ≤ R.reconstructed.top ∧ 0 ≤ R.reconstructed.three ∧ 0 ≤ R.reconstructed.two ∧
    0 ≤ R.reconstructed.one ∧ 0 ≤ R.reconstructed.constant := by
  rw [R.coefficients]
  exact ⟨R.ok.widths _ _,R.ok.widths _ _,R.ok.widths _ _,R.ok.widths _ _,R.ok.widths _ _⟩

end
end SPR.N9.SixValues.Rows
