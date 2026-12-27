import SPR.N9.Residues.Charge
import SPR.N9.Residues.Transport
import SPR.N9.Residues.Harmonic

/-!
# A purely algebraic endpoint bound for the sum of s and π
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

def weight := 2 - L.x L.B / L.x L.γ
def cost (t : ℝ) := rate t 1 + rate t (L.x L.d) + L.weight * rate t (L.x L.B)
def Z := 1 / L.cost (L.x L.b)

theorem x1B : 1 < L.x L.B := L.x1d.trans L.xdB
theorem xBγ : L.x L.B < L.x L.γ := L.xBh.trans L.xhγ
theorem xb1 : L.x L.b < 1 := L.xbξ.trans L.xξ1
theorem weight_one : 1 < L.weight := by
  have h := (div_lt_one (zero_lt_one.trans (L.x1B.trans L.xBγ))).mpr L.xBγ
  unfold weight
  linarith only [h]

theorem cost_bound {t : ℝ} (hp : 0 ≤ t) (ht : t ≤ L.x L.b) :
    L.cost t ≤ rate t 1 + rate t (L.x L.d) + 2 * rate t (L.x L.B) - rate t (L.x L.γ) := by
  have hB := ht.trans_lt (L.xb1.trans L.x1B)
  have hG := hB.trans L.xBγ
  have hu : rate t (L.x L.γ) ≤ L.x L.B / L.x L.γ * rate t (L.x L.B) := by
    have := sub_pos.mpr hB
    have := sub_pos.mpr hG
    have := hp.trans_lt hG
    unfold rate
    field_simp
    linarith only [mul_nonneg hp (sub_pos.mpr L.xBγ).le]
  unfold cost weight
  linarith only [hu]

theorem cost_charge {t : ℝ} (ht : t ≤ L.x L.b) :
    Charge t (L.x L.b) (L.cost t) (L.cost (L.x L.b)) :=
  Charge.add ht (Charge.add ht (Charge.at_root ht L.xb1)
    (Charge.at_root ht (L.xb1.trans L.x1d)))
    (Charge.smul ht (Charge.at_root ht (L.xb1.trans L.x1B)) L.weight_one.le)

theorem Z_pos : 0 < L.Z := one_div_pos.mpr (L.cost_charge le_rfl).right

/-- The sum bound also implies both individual bounds since ξ is left of both roots. -/
theorem pair_sum :
    L.x L.s + L.x L.π < L.x L.ξ + (L.x L.b + L.Z) := by
  obtain ⟨t,ht,h⟩ := L.steep_x
  have hc := L.cost_charge ht.2
  have hk := L.cost_bound ht.1 ht.2
  have hg : 2 / (L.x L.ξ - t) + L.cost t < 1 / (L.x L.s - t) + 2 / (L.x L.π - t) := by
    unfold rate at h hk
    rw [show 2 / (L.x L.ξ - t) = 2 * (1 / (L.x L.ξ - t)) by ring,
      show 2 / (L.x L.π - t) = 2 * (1 / (L.x L.π - t)) by ring]
    linarith only [h,hk]
  exact (pair_bound (ht.2.trans_lt L.xbξ) L.xξs L.xξπ hc.left hg).trans_le
    (add_le_add_right hc.transport _)

end Row
end
end SPR.N9.Residues
