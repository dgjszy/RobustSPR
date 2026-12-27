import SPR.N9.Transport.Signs

/-!
# The translated independent box admits no nonzero weak numerator
-/

namespace SPR.N9.Transport

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

variable {f : ℝ[X]} {c : ℝ} (R : Realization K b d)

theorem active (h : Reference K b) (hc : 0 < c) (e : Bool) :
    Active (box K hc.le zero_le_one) e.toNat := by
  have he := h.edge_lt e hc
  have hd : 0 < (width (box K hc.le zero_le_one) e).coeff 0 := by
    rw [width,coeff_zero_eq_eval_zero,eval_sub,physical h.stable,physical h.stable,full,full,
      taylor_eval,taylor_eval,zero_add]
    exact sub_pos.mpr he
  cases e
  · refine ⟨0,rfl,?_⟩
    simpa [width_coeff] using hd
  refine ⟨1,rfl,?_⟩
  simpa [width_coeff] using hd

theorem no_cross (h : d.chart = .positive) (hc : 0 < c)
    (hd : f.natDegree ≤ 9) (hf : 0 < (oddAxis f).eval (-c))
    (hp : ∀ i, 0 ≤ (evenAxis f).eval (R.t i - c) *
        (evenAxis (R.support.row i).den).eval (R.t i) +
        (R.t i - c) * (oddAxis f).eval (R.t i - c) *
        (oddAxis (R.support.row i).den).eval (R.t i)) : False := by
  have hs : StrictMono R.t := fun i j hij ↦ R.order (live_pos h i) (live_pos h j) hij
  apply (cross_zero hc (R.positive_zero (by rw [h]; rfl)) hf).not_ge
  apply before_first hs (R.pos (live_pos h 0)) (cross_degree c R.ref.degree hd (by decide))
  intro i
  obtain ⟨_,_,_,he,ho⟩ := (R.support.row i).physical_data (R.inside (live_pos h i))
  have hi := hp i
  rw [← cross_eval (t := R.t i) c he ho] at hi
  simpa only [if_pos h,one_mul] using sign_height R (live_pos h i) hi

/-- Failure at every nonzero allowable translation holds even for
weak tests and even with a possible degree drop. -/
theorem strong (h : d.chart = .positive) (hc : 0 < c) (hl : c < start R.ref)
    (hn : f ≠ 0) (hd : f.natDegree ≤ 9) :
    ¬ ∀ a, (box K hc.le zero_le_one).Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w := by
  intro hw
  have H : Reference (box K hc.le zero_le_one) f :=
    ⟨by decide,stable R.ref hc.le zero_le_one le_rfl hl,
      active R.ref hc false,active R.ref hc true,hn,hd,hw⟩
  refine no_cross R h hc hd (odd_positive H hc.le) ?_
  intro i
  have hm := corner_mem (box K hc.le zero_le_one)
    (choice false (d.cell i)) (choice true (d.cell i))
  have hi := pairing_nonneg (H.stable _ hm) (hw _ hm) (Real.sqrt (R.t i - c))
  rw [pairing_axes,Real.sq_sqrt (sub_nonneg.mpr (hl.trans (first_below R h i)).le),
    corner_even,corner_odd,physical R.ref.stable,physical R.ref.stable,full,full,
    taylor_eval,taylor_eval,sub_add_cancel] at hi
  rwa [R.selected (live_pos h i),corner_even,corner_odd]

theorem fails (h : d.chart = .positive) (hc : 0 < c) (hl : c < start R.ref) :
    ¬ (box K hc.le zero_le_one).HasSPR := by
  rintro ⟨f,hd,hf⟩
  have hn : f ≠ 0 := by intro hz; simp [hz] at hd
  exact strong R h hc hl hn hd.le (fun a ha w ↦ (hf a ha w).le)

end
end SPR.N9.Transport

