import SPR.N9.PinCone.Costs
import SPR.N9.SixValues.Charts
import SPR.N9.TripleLine.All

/-!
# Both orientations, with the fixed coefficient preserved

Keep the exact physical data in the existential witnesses. All tests in
a branch use one chart, including the determinant and the cubic readout.
-/
namespace SPR.N9
noncomputable section
open SPR.General SPR.N8 Shift FourValues SixValues Polynomial

namespace FinalFive

theorem single_source (ha : Actual atSingle) :
    ∃ (M : Pole44.Chart) (rev : Bool), M.row = 6 ∧ MonicChart M.D rev := by
  obtain ⟨K,b,d,hk,h,⟨R⟩⟩ := ha
  rcases h with h | h
  · obtain ⟨M,i,f,hf⟩ := Single.direct_source R h
    exact ⟨M,false,i,hf.symm ▸ straight R hk f⟩
  · obtain ⟨M,i,hf⟩ := Single.reciprocal_source R h
    exact ⟨M,true,i,hf.symm ▸ reversed R hk⟩

theorem free_source (ha : Actual atFree) :
    ∃ (M : FreePin.Layout) (rev : Bool), MonicChart M.D rev := by
  obtain ⟨K,b,d,hk,h,⟨R⟩⟩ := ha
  rcases h with h | h
  · obtain ⟨M,f,hf⟩ := FreePin.direct_source R h
    exact ⟨M,false,hf.symm ▸ straight R hk f⟩
  · obtain ⟨M,hf⟩ := FreePin.reciprocal_source R h
    exact ⟨M,true,hf.symm ▸ reversed R hk⟩

structure Readings {D : Data} (R : Rows D) (rev : Bool) : Prop where
  monic : MonicChart D rev
  minors : R.Tests
  oriented : Bands.Signed (!(choice true R.cell)) (area (front R) (back R))
  compatible : Jet.cost R.jw R.jv R.jq = Jet.fourth R.jw R.jv R.jq
  cubic : R.slice rev
  transferred : R.Transfers
  affine : ∃ M : R.Lines,
    TripleLine.Basis R.triple (D.A true true) (D.A false true)
      M.P M.B M.topRight M.bottomRight ∧
    ∀ {r : ℕ} {p : Bool} (u : Pin D r p), 1 ≤ r → r ≤ 7 → r ≠ 2 → r ≠ 6 → R.Tangent M u

theorem readings {D : Data} (R : Rows D) {rev : Bool} (h : MonicChart D rev) :
    Readings R rev := by
  obtain ⟨M⟩ := R.lines
  exact ⟨h,R.tests,direction R,R.compatible,R.slice_test h,R.transfers h,
    M,R.determined M,fun u => R.tangent M u⟩

/-- Failure of the original theorem implies one of these joint necessary conditions. -/
theorem joint_cases (hf : ¬ SPR.General.P 9) :
    Nonempty (Limit.Model Limit.last) ∨
    (∃ (M : Pole44.Chart) (P L : Twin.Pair) (h : M.Early P L) (rev : Bool),
      Readings (M.minorRows h.joint.index) rev ∧
      (M.realFifth h.joint.index L).fifthSigns M.cut ∧
      (M.realFifth h.joint.index L).fifthSigns M.h) ∨
    (∃ (M : FreePin.Layout) (L : Twin.Pair) (rev : Bool), TwoMarks M L ∧
      Readings M.minorRows rev ∧
      (∃ J K A B C r, M.Crossing J K ∧ M.Envelope A B C r ∧
        M.Pricier A B C M.minorRows.jw ∧ M.Pricier A B C M.minorRows.jv ∧
        M.Pricier A B C M.minorRows.jq) ∧
      (M.realFifth L).fifthSigns (M.h-M.ω) ∧ (M.realFifth L).outerSigns ∧
      (M.realFifth L).sixthSigns (M.p-M.ω) (M.q-M.ω)) := by
  rcases trichotomy.mp hf with h | h | h
  · exact Or.inl h.model
  · obtain ⟨M,rev,i,hm⟩ := single_source h
    obtain ⟨P,L,ha⟩ := M.short_test i
    have hb := ha.short.account.actual
    have he := (M.realFifth ha.joint.index L).fifth_iff hb M.su ha.height.1
    exact Or.inr (Or.inl ⟨M,P,L,ha,rev,readings _ hm,he.mp ha.possible,
      keep ha.short.account M.su M.ξs⟩)
  · obtain ⟨M,rev,hm⟩ := free_source h
    obtain ⟨L,he,hp,hn⟩ := Ratio115.of_layout M
    have ht : TwoMarks M L := ⟨M.front,he,hp,hn,M.root_levy L⟩
    exact Or.inr (Or.inr ⟨M,L,rev,ht,readings _ hm,
      FreePin.Layout.paired_prices hm,keep_free ht,free_signs ht⟩)

end FinalFive
end
end SPR.N9
