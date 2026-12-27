import SPR.N9.PinCone.Envelope
import SPR.N9.Adjacent.Physical
import SPR.N9.SixValues.Charts

/-!
# Strict tests of the four-contact envelope from all three price jets

Use the very same jets reconstructed by the selected four original
contacts. Both signs of the cubic and both readings of the box are allowed.
-/
namespace SPR.N9.FreePin.Layout
open Polynomial Set Shift PinCone FourValues Adjacent
noncomputable section
variable {M : Layout} {A B C : ℝ} {r : ℝ → ℝ}

def Pricier (M : Layout) (A B C : ℝ) (u : Jet) : Prop :=
  ∀ t ∈ M.band, (M.D.P false).eval t ≠ 0 → t ≠ M.four.t → t ≠ M.fourH.t →
    ∀ i, Adjacent.cost (t/u.x) u.y (u.x*u.d) i < M.invoice A B C t / (M.D.P false).eval t

theorem Envelope.strict {rev : Bool} (h : M.Envelope A B C r) (hm : MonicChart M.D rev)
    {z : ℝ} (hz : 0 < z) (hn : z = M.four.t ∨ z = M.fourH.t ∨ M.seven.t ≤ z) :
    M.Pricier A B C (Jet.atPoly (M.D.W false) z) := by
  intro t ht he hw hv i
  have ht' : t ≠ z := by
    rcases hn with rfl|rfl|le
    · exact hw
    · exact hv
    exact (ht.2.trans_le le).ne
  exact (Adjacent.width (M.ok.widths false)
    (hm.lengths false 1 (by decide) (Or.inr (by cases rev <;> decide)))
    (hm.lengths false 3 (by decide) (Or.inr (by cases rev <;> decide))) hz ht.1 ht' i).trans
    (h.bound ht he hw hv)

/-- The original chart, the very same two quartics and the three strict tests. -/
theorem paired_prices {rev : Bool} (hm : MonicChart M.D rev) :
    ∃ J K A B C r, M.Crossing J K ∧ M.Envelope A B C r ∧
      M.Pricier A B C M.minorRows.jw ∧ M.Pricier A B C M.minorRows.jv ∧
      M.Pricier A B C M.minorRows.jq := by
  obtain ⟨J,K,hc⟩ := M.crossing
  obtain ⟨A,B,C',u,hu⟩ := hc.envelope
  refine ⟨J,K,A,B,C',u,hc,hu,?_⟩
  rw [M.minorRows.read_w,M.minorRows.read_v,M.minorRows.read_q]
  exact ⟨hu.strict hm M.four.pos (.inl rfl),hu.strict hm M.fourH.pos (.inr (.inl rfl)),
    hu.strict hm M.sevenH.pos (.inr (.inr M.order_pq.le))⟩

end
end SPR.N9.FreePin.Layout
