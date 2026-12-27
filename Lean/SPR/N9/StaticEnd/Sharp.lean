import SPR.N9.StaticEnd.Primitive
import SPR.N9.StaticEnd.Rank

/-!
# The five surviving witnesses need only a one-dimensional kernel

This is an existence statement about a selected grid. Other grids
are not assumed to have a primitive representation.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound
open Shift FinalFive

/-- Rank four, expressed by a spanning polynomial with a nonzero leading
coefficient. The ten masses are all positive for the very same polynomial. -/
def Grid.sharp (L : Grid) (G : ℝ[X]) :=
  L.admits G ∧ G.natDegree = 4 ∧
    ∀ Z : ℝ[X], Z.natDegree ≤ 4 → L.kernel Z → ∃ c : ℝ, Z = C c * G

theorem Circuit.sharp (C : Circuit) (hc : IsCoprime C.F C.G)
    (hf : C.F.natDegree = 4) (hg : C.G.natDegree = 4) :
    ∃ L : Grid, L.M = C.M ∧ L.rev = C.rev ∧ L.t = C.t ∧ L.sharp C.G := by
  obtain ⟨L,hm,hr,ht,h⟩ := C.to_grid
  exact ⟨L,hm,hr,ht,h.admits,hg,fun _ hz hk => h.unique hc hf hz hk⟩

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

theorem sharp_positive (R : Realization K b d) (hd : d.chart = .positive) :
    ∃ L : Grid, L.M.box = K ∧ L.rev = false ∧ L.t = R.t ∧ L.sharp (oddAxis b) := by
  obtain ⟨C,hm,hr,ht,_,hf,hg⟩ := ten R hd
  have he : (evenAxis b).natDegree = 4 := by
    apply (show (evenAxis b).natDegree ≤ 4 from evenAxis_degree_le R.ref.degree).antisymm
    apply le_natDegree_of_ne_zero
    rw [coeff_evenAxis]
    exact mul_ne_zero (by norm_num) R.ref.inner_pos.2.ne'
  have ho : (oddAxis b).natDegree = 4 := by
    apply (show (oddAxis b).natDegree ≤ 4 from oddAxis_degree_le R.ref.degree).antisymm
    apply le_natDegree_of_ne_zero
    rw [coeff_oddAxis]
    exact mul_ne_zero (by norm_num) (R.positive_top (by rw [hd]; rfl)).ne'
  obtain ⟨L,h₁,h₂,h₃,hs⟩ := C.sharp (by rw [hf,hg]; exact R.ref.coprime)
    (hf.symm ▸ he) (hg.symm ▸ ho)
  exact ⟨L,by rw [h₁,hm,same_box],h₂.trans hr,h₃.trans ht,hg ▸ hs⟩

theorem sharp_nine {R : Realization K b d} {D : Data} {rev : Bool}
    (h : D.Valid) (hn : Nine D) (hl : 0 < (D.P false).coeff 3) (hx : linked R D rev) :
    ∃ L : Grid, L.M.box = K ∧ L.rev = rev ∧ L.t 0 = 0 ∧ L.sharp (-D.P true) := by
  obtain ⟨C,hm,hr,ht,hf,hg⟩ := insert h hn _ hx.axes
  have ho := h.hi.antisymm (le_natDegree_of_ne_zero h.lead.ne')
  obtain ⟨L,h₁,h₂,h₃,hs⟩ := C.sharp (by rw [hf,hg]; exact disjoint h hl)
    (by rw [hf]; exact full h hl) (by rw [hg,natDegree_neg,ho])
  exact ⟨L,by rw [h₁,hm,same_box],h₂.trans hr,by rw [h₃,ht],hg ▸ hs⟩

theorem sharp_ends (R : Realization K b d) (hw : ∀ i, K.lower i < K.upper i)
    (hd : atSingle d ∨ atFree d) :
    ∃ (L : Grid) (G : ℝ[X]), L.M.box = K ∧ L.t 0 = 0 ∧ L.sharp G := by
  rcases ends R hw hd with ⟨M,r,hi,h,_⟩|⟨M,r,h,_⟩
  · obtain ⟨L,hk,_,ht,hs⟩ := sharp_nine M.ok (single M hi) (M.minorRows hi).pos h
    exact ⟨L,_,hk,ht,hs⟩
  obtain ⟨L,hk,_,ht,hs⟩ := sharp_nine M.ok (free M) M.minorRows.pos h
  exact ⟨L,_,hk,ht,hs⟩

theorem sharp_criterion :
    ¬ SPR.General.P 9 ↔ ∃ (L : Grid) (G : ℝ[X]), L.sharp G := by
  constructor
  · intro hf
    rcases trichotomy.mp hf with h|⟨_,_,_,hw,hd,⟨R⟩⟩|⟨_,_,_,hw,hd,⟨R⟩⟩
    · obtain ⟨_,_,⟨R⟩⟩ := h.physical
      obtain ⟨L,_,_,_,hs⟩ := sharp_positive R rfl
      exact ⟨L,_,hs⟩
    · obtain ⟨L,G,_,_,hs⟩ := sharp_ends R hw (Or.inl hd)
      exact ⟨L,G,hs⟩
    obtain ⟨L,G,_,_,hs⟩ := sharp_ends R hw (Or.inr hd)
    exact ⟨L,G,hs⟩
  rintro ⟨L,G,h⟩
  exact hankel_criterion.mpr ⟨L,G,h.1⟩

end
end SPR.N9.StaticEnd
