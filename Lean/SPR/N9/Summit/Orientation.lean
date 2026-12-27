import SPR.N9.Summit.Half
import SPR.N9.Residues.Product
import SPR.N9.Middle.Close

/-!
# The only remaining negative word supplies a preferred ten-row certificate
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

def preferred : Prop := 0 < gain L.D L.f L.g

def fan (h : L.preferred) : Fan :=
  ⟨L.D,L.ok,L.a₀,L.b₀,L.u₀,L.v₀,L.f₀,L.g₀,L.w₀,h⟩

theorem either_side : L.preferred ∨ L.flip.preferred := by
  by_cases h : L.preferred
  · exact Or.inl h
  right
  change 0 < gain L.D.flip L.g⁻¹ L.f⁻¹
  unfold preferred at h
  linarith only [allocate L.ok L.f₀ L.g₀,h]

/-- The orientation is selected only once and retains the ten original rows. -/
theorem extract {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (hc : d.chart = .negative) :
    ∃ M : Row, (M.D = Normal.raw R ∨ M.D = (Normal.raw R).flip) ∧ M.preferred := by
  have hz : d.chart.zero = false := by rw [hc]; rfl
  have ht : d.chart.top = false := by rw [hc]; rfl
  have hd : d ∈ Bend.negative := List.mem_filter.mpr ⟨Beam.exclusion.mem R,by simp [hc]⟩
  obtain ⟨h₄,h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp Bend.cover.2.2 _ hd)
  obtain ⟨⟨f⟩,⟨g⟩⟩ := R.twice h₄
  have hv := raw_valid R hz ht
  have hn : ¬ four d = true := by
    intro hf
    obtain ⟨M,q,_,hq⟩ := Bend.extract R hc
    exact (hq.fourth hf).2.2 (Middle.exceeds M hq.peel)
  have ha := (Bool.or_eq_true_iff.mp h).resolve_left hn
  simp only [Bend.mirror,Bool.and_eq_true] at ha
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₅⟩,h₆⟩,h₇⟩ := ha
  obtain ⟨⟨a⟩,⟨c⟩⟩ := R.twice h₁
  obtain ⟨u⟩ := R.marked h₂
  obtain ⟨v⟩ := R.marked h₃
  obtain ⟨w⟩ := R.marked h₅
  obtain ⟨y⟩ := R.marked h₆
  obtain ⟨⟨m⟩,⟨z⟩⟩ := R.twice h₇
  let T : Row := ⟨_,hv,rawPin ht a,rawPin ht c,rawPin ht u,rawPin ht v,
    rawPin ht f,rawPin ht g,rawPin ht w,rawPin ht y,rawPin ht m,rawPin ht z⟩
  rcases T.either_side with ht|ht
  · exact ⟨T,.inl rfl,ht⟩
  exact ⟨T.flip,.inr rfl,ht⟩

end
end SPR.N9.Residues.Row
