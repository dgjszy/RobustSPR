import SPR.General.FixedFactor.Test

/-!
# Failure with a prescribed stable factor

A positive dependence of product rows gives a zero moment relation on
the original contacts. Choosing a small dependence and interpolating
at distinct coordinates forces exactly n+q+1 nodes.
-/

namespace SPR.General.FixedFactor

open Polynomial WideBoxes Regular Essential Set

noncomputable section

variable {n q : ℕ} {K : RawBox n} {b g : ℝ[X]}

/-- Interpolate a representative signed height at each coordinate.
Coincident nodes may have different magnitudes at a physical endpoint. -/
theorem prescribe (H : Weak K b) (s : Finset ℝ)
    (hs : ∀ x ∈ s, ∃ R : Node K b, R.x = x) :
    ∃ P : ℝ[X], P.natDegree ≤ s.card - 1 ∧
      ∀ R : Node K b, R.x ∈ s → 0 < R.l * P.eval R.x := by
  classical
  let r (x : ℝ) := if h : x ∈ s then (hs x h).choose.l else 0
  refine ⟨Lagrange.interpolate s id r, natDegree_le_iff_degree_le.mpr
    (Lagrange.degree_interpolate_le r Function.injective_id.injOn), fun R hr ↦ ?_⟩
  have he : (Lagrange.interpolate s id r).eval R.x = r R.x :=
    Lagrange.eval_interpolate_at_node r Function.injective_id.injOn hr
  rw [he, show r R.x = (hs _ hr).choose.l from dif_pos hr]
  exact R.same_sign _ H (hs _ hr).choose_spec.symm

/-- Any fixed nonconstant stable factor works on a box with just n+1
essential contact coordinates. The same box works for every factor. -/
theorem repair (H : EssentialContacts K b) (hg : IsHurwitz g) (hd : 0 < g.natDegree) :
    Solved K g := by
  obtain ⟨D, _, hc, hh⟩ := H.2
  have he : (D.support : Set ℝ) = coordinates K b := hh D
  obtain ⟨P, hp, hm⟩ := prescribe H.1 D.support (by
    intro x hx
    change x ∈ coordinates K b
    rw [← he]
    exact hx)
  refine (criterion H.1 hg).mpr ⟨P, by omega, fun R ↦ hm R ?_⟩
  change R.x ∈ (D.support : Set ℝ)
  rw [he]
  exact ⟨R, rfl⟩

private theorem failed_moment (H : Weak K b) (hg : IsHurwitz g) (hf : ¬Solved K g) :
    ∃ k ≤ n + g.natDegree + 1, ∃ (R : Fin k → Node K b) (w : Fin k → ℝ),
      (∑ i, w i) = 1 ∧ (∀ i, 0 < w i) ∧
      ∀ P : ℝ[X], P.natDegree ≤ n + g.natDegree - 1 →
        ∑ i, w i * ((R i).l * P.eval (R i).x) = 0 := by
  let m := n + g.natDegree
  let u := vec m (g * b)
  let f := rowFunctional u
  have hn := H.order
  have hz : (0 : RowSpace m) ∈ convexHull ℝ (tests K g) := by
    by_contra he
    obtain ⟨l, d, hd, hl⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _) (isCompact_convexHull_of_isCompact (compact K g)).isClosed he
    apply hf
    refine (row_criterion (by omega) H.stable hg).mpr
      ⟨fun i ↦ l (Pi.single i 1), fun r hr ↦ ?_⟩
    rw [← Witness.functional_coordinates]
    exact (by simpa using hd : 0 < d).trans (hl _ (subset_convexHull ℝ _ hr))
  have hu : f ≠ 0 := by
    intro he
    have h0 : u = 0 := by
      funext i
      have hh : f (Pi.single i 1) = 0 := by rw [he]; rfl
      simpa [f, rowDot, Pi.single_apply] using hh
    have hh : numeratorPoly u = g * b := from_vec (bound H.degree)
    rw [h0] at hh
    exact mul_ne_zero (nz hg) H.ne (by simpa [numeratorPoly, polynomial] using hh.symm)
  have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hu
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  have hpos (r) (ha : r ∈ tests K g) : 0 ≤ f r := by
    obtain ⟨⟨v, x⟩, ⟨hv, hx⟩, rfl⟩ := ha
    have ha' := K.contains_polynomial v (fun i ↦ ⟨hv.1 i, hv.2 i⟩)
    obtain ⟨c, hc, he⟩ := rescale hg ha' H.degree hx
    exact (mul_nonneg hc.le (nonnegative H ha' hx)).trans_eq he.symm
  obtain ⟨k, hk, z, w, h, _, hsum, hzero⟩ := convexHull_zero_contacts hz f hpos
  have node (i) : ∃ R : Node K b, compactRow (g * R.den) R.x = z i := by
    obtain ⟨⟨v, x⟩, ⟨hv, hx⟩, he⟩ := (h i).1
    have ha := K.contains_polynomial v (fun j ↦ ⟨hv.1 j, hv.2 j⟩)
    obtain ⟨c, hc, hz'⟩ := rescale hg ha H.degree hx
    have hp := hz'.symm.trans ((congrArg f he).trans (h i).2.1)
    obtain ⟨R, ha', hx'⟩ := node_of_zero H ha hx ((mul_eq_zero.mp hp).resolve_left hc.ne')
    exact ⟨R, by rw [ha', hx']; exact he⟩
  choose R hR using node
  refine ⟨k, hk.trans_eq hr, R, w, hsum, fun i ↦ (h i).2.2, fun P hd ↦ ?_⟩
  obtain ⟨p, hp, he⟩ := lift H hg (compactPullback_degree_le (n + g.natDegree - 1) P)
  let v := vec m p
  have ht (i) : rowDot (z i) v = (R i).l * P.eval (R i).x := by
    rw [← hR, identity H hg, show numeratorPoly v = p from from_vec hp, he,
      compactScalarEval_pullback hd (R i).unit]
  simpa only [map_sum, map_smul, smul_eq_mul, map_zero, rowFunctional_apply, ht] using
    congrArg (rowFunctional v) hzero

/-- Sorting loses neither an original frequency nor an endpoint test. -/
theorem ordered (H : Weak K b) (hg : IsHurwitz g) (hf : ¬Solved K g) :
    ∃ (R : Fin (n + g.natDegree + 1) → Node K b) (w : Fin (n + g.natDegree + 1) → ℝ),
      StrictMono (fun i ↦ (R i).x) ∧ (∀ i, 0 < w i) ∧
      ∀ P : ℝ[X], P.natDegree ≤ n + g.natDegree - 1 →
        ∑ i, w i * ((R i).l * P.eval (R i).x) = 0 := by
  classical
  obtain ⟨k, hk, R, w, hw, hp, hm⟩ := failed_moment H hg hf
  let x (i) := (R i).x
  let s := Finset.univ.image x
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hw
    exact zero_ne_one hw
  have hs : n + g.natDegree + 1 ≤ s.card := by
    by_contra! h
    obtain ⟨P, hd, hP⟩ := prescribe H s (by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨R i, rfl⟩)
    have ht (i) : 0 < w i * ((R i).l * P.eval (R i).x) :=
      mul_pos (hp _) (hP _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    exact (Finset.sum_pos (fun i _ ↦ ht i) hne).ne' (hm P (by omega))
  have hu : s.card ≤ k := Finset.card_image_le.trans (by simp)
  have he : k = n + g.natDegree + 1 := by omega
  have hi : Function.Injective x := by
    have hh : s.card = (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hi : Set.InjOn x ↑(Finset.univ : Finset (Fin k)) := Finset.card_image_iff.mp hh
    rw [Finset.coe_univ] at hi
    exact Set.injOn_univ.mp hi
  subst k
  let e := Tuple.sort x
  refine ⟨R ∘ e, w ∘ e, (Tuple.monotone_sort _).strictMono_of_injective
    (hi.comp e.injective), fun i ↦ hp _, fun P hd ↦ ?_⟩
  exact (Equiv.sum_comp e (fun j ↦ w j * ((R j).l * P.eval (R j).x))).trans (hm P hd)

end

end SPR.General.FixedFactor
