import SPR.N9.EarlyFour.Residues
import SPR.N9.EarlyFour.Physical

/-!
# A single affine remainder with its zero strictly between the two pins

The pole can be the actual fifth mark. Its amplitude and both slopes
are fixed by a,b. Reading the line elsewhere does not change the pole.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open EarlyFour
variable (D : Frame)

def residualA (v : ℝ) :=
  (D.η - D.a) * D.a * (EarlyFour.left D.a D.b D.c D.entryA D.entry (D.axisRate D.a) -
    (D.b - D.a) * (v - D.c) * (D.entryA - D.entry) / (v - D.a))

def residualB (v : ℝ) :=
  (D.b - D.η) * D.b * (EarlyFour.right D.a D.b D.c D.entryA D.entry (D.axisRate D.b) -
    (D.b - D.a) * (v - D.c) * (D.entryA - D.entry) / (v - D.b))

def jetLine (v z : ℝ) := D.residualA v * (D.b - z) + D.residualB v * (D.a - z)

def earlySquare (z : ℝ) := (D.a - z)^2 * (D.b - z)^2

def debitFour (v z : ℝ) :=
  D.earlyFour z + cover D.c D.η z * offer z D.a D.b v D.entryA D.entry +
  D.earlySquare z * EarlyFour.reserve D.a D.b D.c D.η z v D.entryA D.entry

theorem line_deficit (v z : ℝ) :
    budget D.a D.b D.c D.η z D.entryA D.entry (D.axisRate D.a) (D.axisRate D.b) -
      EarlyFour.base D.a D.b D.c D.η z v D.entryA D.entry =
    (D.a - z) * (D.b - z) * D.jetLine v z := by
  unfold budget EarlyFour.base jetLine residualA residualB
  generalize EarlyFour.left _ _ _ _ _ _ = l
  generalize EarlyFour.right _ _ _ _ _ _ = r
  generalize (D.b - D.a) * (v - D.c) * (D.entryA - D.entry) / (v - D.a) = u
  generalize (D.b - D.a) * (v - D.c) * (D.entryA - D.entry) / (v - D.b) = w
  ring

theorem jet_balance {v z : ℝ} (hv : D.c < v) (hz : z < v) :
    (D.b - D.a)^3 * (D.earlySquare z - D.debitFour v z) =
      (D.a - z) * (D.b - z) * D.jetLine v z := by
  rw [← D.line_deficit,← D.early_balance,residues _ _ _ _ D.ab' hz (D.bc.trans hv)]
  unfold debitFour earlySquare
  ring

namespace Live
variable {D} (h : D.Live)
include h

theorem coefficients {v : ℝ} (hv : D.c < v) (hd : v < D.d) :
    0 < D.residualA v ∧ 0 < D.residualB v := by
  have hh := h.actual_prices
  have hs : D.entryA = D.entry * D.dropRatio^2 := by
    rw [dropRatio,Real.sq_sqrt (div_pos (hh.1.trans hh.2) hh.1).le]
    field_simp [hh.1.ne']
  have ht := slopes hh.1 h.rising hs (RentDrop.pos D.ab' (D.bc.trans hv))
    (h.measured (D.bc.trans hv) hd)
  obtain ⟨hl,hr⟩ := payments D.ab' D.bc hv ht.1 ht.2
  exact ⟨mul_pos (mul_pos (sub_pos.mpr (D.aρ.trans D.ρη)) D.athe) (sub_pos.mpr hl),
    mul_pos (mul_pos (sub_pos.mpr D.ηb) (D.athe.trans D.ab')) (sub_pos.mpr hr)⟩

theorem earlier {v z : ℝ} (hv : D.c < v) (hd : v < D.d) (hz : z < D.a) :
    D.debitFour v z < D.earlySquare z := by
  obtain ⟨ha,hb⟩ := h.coefficients hv hd
  have h₁ := sub_pos.mpr hz
  have h₂ := sub_pos.mpr (hz.trans D.ab')
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (pow_pos (sub_pos.mpr D.ab') 3).le
  rw [D.jet_balance hv (hz.trans (D.ab'.trans (D.bc.trans hv)))]
  exact mul_pos (mul_pos h₁ h₂) (add_pos (mul_pos ha h₂) (mul_pos hb h₁))

theorem later {v z : ℝ} (hv : D.c < v) (hd : v < D.d) (hb : D.b < z) (hz : z < v) :
    D.earlySquare z < D.debitFour v z := by
  obtain ⟨hu,hw⟩ := h.coefficients hv hd
  have h₁ := sub_neg.mpr (D.ab'.trans hb)
  have h₂ := sub_neg.mpr hb
  apply sub_neg.mp
  apply neg_of_mul_neg_right _ (pow_pos (sub_pos.mpr D.ab') 3).le
  rw [D.jet_balance hv hz]
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h₁ h₂)
    (add_neg (mul_neg_of_pos_of_neg hu h₂) (mul_neg_of_pos_of_neg hw h₁))

end Live
end
end SPR.N9.Twelve.Frame
