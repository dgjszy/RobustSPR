import SPR.General.Prescribed.Interval
import SPR.General.FixedFactor.Open

/-!
# The residue has constant strict sign along the full pole interval

For each fixed real numerator the strict frequency test is open in
the pole. On an unsolved original box zero residue is impossible,
as are both signs at the same point. Connectedness propagates the
sign across the entire feasible interval, with all numerators allowed.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes Essential Set

noncomputable section

variable {n : ℕ} {K : RawBox n} {r : ℝ} {f : ℝ[X]}

private def linear (r : ℝ) : RowSpace 1 := vec 1 (X + C r)

private theorem continuous_linear : Continuous linear := by
  apply continuous_pi
  intro i
  simp only [linear, vec, coeff_add, coeff_C]
  split <;> fun_prop

@[simp] private theorem to_linear (r : ℝ) : numeratorPoly (linear r) = X + C r :=
  from_vec (natDegree_X_add_C r).le

private theorem good_iff (hs : K.Stable) (hr : 0 < r) (hd : f.natDegree = n + 1) :
    Works K r f ↔ FixedFactor.Good (K.lower, K.upper) (linear r) (vec (n + 1) f) := by
  constructor
  · intro h u hu x hx
    have ha := K.contains_polynomial _ (Cover.mix_mem K hu)
    have he := FixedFactor.degree ha (factor_stable hr)
    rw [natDegree_X_add_C] at he
    rw [to_linear]
    exact FixedFactor.compact_pos he hd (Nat.succ_pos _)
      ((Segment.frequencySPR_iff_pairing_pos
      (Polytope.hurwitz_mul (hs _ ha) (factor_stable hr))).mp (h.2 _ ha)) _ hx
  · intro h
    have hh := h.exact hs (by simp) (by rw [to_linear]; exact factor_stable hr)
    simp only [to_linear, from_vec hd.le] at hh
    exact hh

/-- No change to the numerator is needed locally. -/
theorem fixed_open (hs : K.Stable) (f : ℝ[X]) : IsOpen {r | 0 < r ∧ Works K r f} := by
  let F (r : ℝ) := ((K.lower, K.upper), linear r, vec (n + 1) f)
  have hc : Continuous F := continuous_const.prodMk
    (continuous_linear.prodMk continuous_const)
  apply isOpen_iff_forall_mem_open.mpr
  rintro r ⟨hr, hw⟩
  refine ⟨_, ?_, (isOpen_Ioi (a := (0 : ℝ))).inter ((FixedFactor.open_good n 1).preimage hc),
    hr, (good_iff hs hr hw.1).mp hw⟩
  exact fun s h ↦ ⟨h.1, (good_iff hs h.1 hw.1).mpr h.2⟩

theorem open_domain (hs : K.Stable) : IsOpen (domain K) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro r ⟨hr, hw⟩
  obtain ⟨g, hg⟩ := linear_iff.mp hw
  exact ⟨{r | 0 < r ∧ Works K r g}, fun _ h ↦ ⟨h.1, linear_iff.mpr ⟨g, h.2⟩⟩, fixed_open hs g, hr, hg⟩

/-- The orientation σ = 1 selects positive residues, σ = -1 negative ones. -/
def side (K : RawBox n) (σ : ℝ) : Set ℝ :=
  {r | 0 < r ∧ ∃ f, Works K r f ∧ 0 < σ * f.eval (-r)}

theorem open_side (hs : K.Stable) (σ : ℝ) : IsOpen (side K σ) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro r ⟨hr, f, hf, hp⟩
  refine ⟨_, ?_, (fixed_open hs f).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ)))
      ((continuous_const (y := σ)).mul (f.continuous.comp continuous_neg))),
    ⟨hr, hf⟩, hp⟩
  exact fun _ h ↦ ⟨h.1.1, f, h.1.2, h.2⟩

theorem orientation (hs : K.Stable) (hk : ¬ K.Solved) :
    (∀ r : ℝ, 0 < r → ∀ f, Works K r f → 0 < f.eval (-r)) ∨
    (∀ r : ℝ, 0 < r → ∀ f, Works K r f → f.eval (-r) < 0) := by
  have hx (r) (hr : 0 < r) (f) (hf : Works K r f) : f.eval (-r) ≠ 0 :=
    fun he ↦ hk (remove hr hs hf.1.le hf.2 he)
  have hcov : domain K ⊆ side K 1 ∪ side K (-1) := by
    rintro r ⟨hr, hw⟩
    obtain ⟨f, hf⟩ := linear_iff.mp hw
    rcases lt_or_gt_of_ne (hx _ hr f hf) with h | h
    · exact Or.inr ⟨hr, f, hf, by simpa using h⟩
    · exact Or.inl ⟨hr, f, hf, by simpa using h⟩
  by_contra! h
  obtain ⟨⟨r, hr, f, hf, hn⟩, s, hs', g, hg, hp⟩ := h
  have h₁ : (domain K ∩ side K 1).Nonempty :=
    ⟨s, ⟨hs', linear_iff.mpr ⟨g, hg⟩⟩, hs', g, hg, by simpa using hp.lt_of_ne (hx _ hs' _ hg).symm⟩
  have h₂ : (domain K ∩ side K (-1)).Nonempty :=
    ⟨r, ⟨hr, linear_iff.mpr ⟨f, hf⟩⟩, hr, f, hf, by simpa using hn.lt_of_ne (hx _ hr _ hf)⟩
  obtain ⟨t, _, ⟨ht, u, hu, hu'⟩, _, v, hv, hv'⟩ :=
    (interval hs).isPreconnected _ _ (open_side hs 1) (open_side hs (-1)) hcov h₁ h₂
  simp only [one_mul, neg_one_mul, neg_pos] at hu' hv'
  exact hk (opposite ht hs hu hv hu' hv'.le)

end

end SPR.General.Prescribed
