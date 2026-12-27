import SPR.N9.Transport.Failure

/-!
# The exact one-sided contraction after translation
-/

namespace SPR.N9.Transport

noncomputable section

open Polynomial Set SPR.General SPR.General.Loss

/-- Unit parameters for nine independent coefficients and one compact frequency. -/
def domain : Set ((Fin 9 → ℝ) × ℝ) := Icc 0 1 ×ˢ Icc 0 1

variable (K : Box 9) (c : ℝ)

/-- Point in the translated box in terms of independent unit parameters. -/
def interpolate (r : ℝ) (v : Fin 9 → ℝ) (j : Fin 9) : ℝ :=
  endpoint K c r false j + v j * (endpoint K c r true j - endpoint K c r false j)

/-- Continuous extension of the family to all real scale parameters. -/
def rows (p : ℝ × ((Fin 9 → ℝ) × ℝ)) : RowSpace 9 :=
  compactRow (monicPoly (interpolate K c p.1 p.2.1)) p.2.2

theorem continuous_endpoint (u : Bool) (j : Fin 9) :
    Continuous (fun r ↦ endpoint K c r u j) := by
  have h (v : Bool) : Continuous (fun r ↦ read K c r j v) := by
    cases v
    · simp only [read,lower_end]
      exact continuous_const
    simp only [read,upper_end,coeff_add,coeff_C_mul]
    split <;> fun_prop
  unfold endpoint
  split
  · exact h _
  · exact (h _).neg

theorem continuous_rows : Continuous (rows K c) := by
  let f (p : ℝ × ((Fin 9 → ℝ) × ℝ)) := (interpolate K c p.1 p.2.1,p.2.2)
  have h₁ : Continuous (fun p : ℝ × ((Fin 9 → ℝ) × ℝ) ↦ interpolate K c p.1 p.2.1) := by
    apply continuous_pi
    intro j
    have hj : Continuous (fun p : ℝ × ((Fin 9 → ℝ) × ℝ) ↦ p.2.1 j) :=
      (continuous_apply j).comp (continuous_fst.comp continuous_snd)
    have he (u : Bool) : Continuous (fun p : ℝ × ((Fin 9 → ℝ) × ℝ) ↦
        endpoint K c p.1 u j) := (continuous_endpoint K c u j).comp continuous_fst
    exact (he false).add (hj.mul ((he true).sub (he false)))
  have hf : Continuous f := h₁.prodMk (continuous_snd.comp continuous_snd)
  change Continuous ((fun x : (Fin 9 → ℝ) × ℝ ↦
    compactRow (n := 9) (monicPoly x.1) x.2) ∘ f)
  exact (continuous_compactRow 9).comp hf

private theorem interpolate_scalar {a l u : ℝ} (h : l ≤ a ∧ a ≤ u) :
    ∃ x ∈ Icc (0 : ℝ) 1, l + x * (u-l) = a := by
  rcases (h.1.trans h.2).eq_or_lt with he | hl
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
  · have hp := sub_pos.mpr hl
    refine ⟨(a-l)/(u-l), ⟨div_nonneg (sub_nonneg.mpr h.1) hp.le, ?_⟩, ?_⟩
    · exact (div_le_one hp).mpr (by linarith only [h.2])
    · rw [div_mul_cancel₀ _ hp.ne']
      ring

variable {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)

theorem rows_image :
    (fun x ↦ rows K c (r,x)) '' domain = (box K hc hr).compactRows := by
  let J := box K hc hr
  ext row
  constructor
  · rintro ⟨⟨v,s⟩,⟨hv,hs⟩,rfl⟩
    refine ⟨(interpolate K c r v,s), ⟨Box.mem_coefficients_iff.mpr ?_,hs⟩,rfl⟩
    intro j
    have hw := sub_nonneg.mpr (J.ordered j)
    change J.lower j ≤ J.lower j + v j * (J.upper j - J.lower j) ∧
      J.lower j + v j * (J.upper j - J.lower j) ≤ J.upper j
    refine ⟨le_add_of_nonneg_right (mul_nonneg (hv.1 j) hw), ?_⟩
    have h := mul_le_mul_of_nonneg_right (show v j ≤ 1 from hv.2 j) hw
    linarith
  · rintro ⟨⟨a,s⟩,⟨ha,hs⟩,rfl⟩
    choose v hv he using fun j ↦ interpolate_scalar (Box.mem_coefficients_iff.mp ha j)
    have hve : interpolate K c r v = a := funext he
    refine ⟨(v,s), ⟨⟨fun j ↦ (hv j).1, fun j ↦ (hv j).2⟩,hs⟩, ?_⟩
    unfold rows
    dsimp only
    rw [hve]

theorem strictAt_iff :
    strictAt (rows K c) domain r ↔ (box K hc hr).StrictRows := by
  rw [Box.StrictRows, ← rows_image K hc hr]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b, fun x ⟨y,hy,he⟩ ↦ he ▸ hb y hy⟩
  · rintro ⟨b,hb⟩
    exact ⟨b, fun y hy ↦ hb _ ⟨y,hy,rfl⟩⟩

theorem fixed {b : ℝ[X]} (H : Reference K b) (hl : c < start H) :
    (box K hc le_rfl).HasSPR := by
  have hs := stable H hc le_rfl zero_le_one hl
  by_contra hf
  obtain ⟨⟨j,hj,hp⟩,_⟩ := active_of_failure (by decide) hs hf
  change endpoint K c 0 false j < endpoint K c 0 true j at hp
  simp [endpoint,read,hj,axisEnd] at hp

/-- Every failed translated family yields a new actual contact certificate
at a strictly positive retained fraction of the even width. -/
theorem first_loss {b : ℝ[X]} (H : Reference K b) (hl : c < start H)
    (hf₁ : ¬ (box K hc zero_le_one).HasSPR) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ 1 ∧ ¬ (box K hc hr.le).HasSPR ∧
      Nonempty (box K hc hr.le).ContactCertificate := by
  have hD : IsCompact domain := isCompact_Icc.prod isCompact_Icc
  have hd : domain.Nonempty := ⟨(0,0), ⟨le_rfl,by exact fun _ ↦ zero_le_one⟩,
    ⟨le_rfl,zero_le_one⟩⟩
  have h₀ : strictAt (rows K c) domain 0 := (strictAt_iff K hc le_rfl).mpr
    ((box K hc le_rfl).strictRows_of_hasSPR
      (stable H hc le_rfl zero_le_one hl) (fixed K hc H hl))
  have h₁ : ¬ strictAt (rows K c) domain 1 := by
    intro hh
    have ht := (strictAt_iff K hc zero_le_one).mp hh
    obtain ⟨b,hb,_,_,hpos⟩ := (box K hc zero_le_one).exists_numerator_of_strictRows
      (stable H hc zero_le_one le_rfl hl) ht
    exact hf₁ ⟨b,hb,hpos⟩
  obtain ⟨s, h, hfail, ⟨b,hb,hw⟩, _⟩ :=
    SPR.General.exists_first_loss (continuous_rows K c) hD hd h₀ h₁
  let J := box K hc h.1.le
  have hJ : J.Stable := stable H hc h.1.le h.2 hl
  have hF : ¬ J.HasSPR := fun hh ↦
    hfail ((strictAt_iff K hc h.1.le).mpr (J.strictRows_of_hasSPR hJ hh))
  refine ⟨s, h.1, h.2, hF, Box.exists_contactCertificate hJ hF b hb ?_⟩
  rw [← rows_image]
  rintro row ⟨y,hy,rfl⟩
  exact hw y hy

end
end SPR.N9.Transport

