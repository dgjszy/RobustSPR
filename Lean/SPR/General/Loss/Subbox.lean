import SPR.General.Loss.Corner
import SPR.General.Loss.TwoSources

/-!
# A weak solution strictifies on every proper subbox

The two-source degree bound, applied to the two corners of the opposite
side, forces a contact on each side of each parity. The same contact
also minimizes in any stable enclosing box with the same weak numerator.
Thus every single ordinary endpoint must agree in a failed subbox.
-/

namespace SPR.General.Loss

open Polynomial Set RadiusBound

variable {n : ℕ} {J K : Box n} {b : ℝ[X]}

namespace Alternating

variable (A : Alternating J b)

/-- Both signs of each axis occur among the selected positive contacts. -/
theorem covers (h : Reference J b) (even s : Bool) :
    ∃ i, ∃ w : ℝ, A.nodes i ∈ Ioo (0 : ℝ) 1 ∧ 0 < w ∧
      w ^ 2 / (1 + w ^ 2) = A.nodes i ∧ Segment.pairing (A.row i).den b w = 0 ∧
      (if even then decide ((evenAxis b).eval (w ^ 2) < 0)
        else decide ((oddAxis b).eval (w ^ 2) < 0)) = s := by
  let g (u : Bool) := corner J (if even then !s else u) (if even then u else !s)
  have hg (u) : J.Contains (g u) := corner_mem _ _ _
  obtain ⟨i,hi,ha,hc⟩ := A.third_source h (hg false) (hg true)
  obtain ⟨w,hw,hh,hz,he,ho⟩ := (A.row i).physical h hi
  refine ⟨i,w,hi,hw,hh,hz,?_⟩
  have hv := (h.vertex (A.row i).mem hw.ne' hz).trans (contact_corner J b hw he ho)
  have hg' (u) : (A.row i).den ≠ g u := by cases u <;> assumption
  let e := decide ((evenAxis b).eval (w ^ 2) < 0)
  let o := decide ((oddAxis b).eval (w ^ 2) < 0)
  change (if even then e else o) = s
  change (A.row i).den = corner J e o at hv
  by_contra hne
  apply hg' (if even then o else e)
  rw [hv]
  cases even
  · have hh' : o = !s := by
      have h' : o ≠ s := hne
      exact Bool.eq_not_of_ne h'
    simp [g,hh']
  · have hh' : e = !s := by
      have h' : e ≠ s := hne
      exact Bool.eq_not_of_ne h'
    simp [g,hh']

include A in
/-- Each endpoint of the outer box is reached inside the failed box. -/
theorem outer_endpoint (h : Reference J b) (hs : K.Stable)
    (hsub : ∀ a, J.Contains a → K.Contains a)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w)
    (j : Fin n) (v : Bool) :
    ∃ a : ℝ[X], J.Contains a ∧ a.coeff j = if v then K.upper j else K.lower j := by
  let q := (j.val / 2 % 2 == 0)
  let s := if v then q else !q
  obtain ⟨i,w,_,hp,_,hz,hsgn⟩ := A.covers h (decide (j.val % 2 = 0)) s
  have ha := (A.row i).mem
  obtain ⟨he,ho⟩ := h.axes_ne ha hp.ne' hz
  have hv := eq_contactVertex_of_active_axes hs (hsub _ ha) hw hp.ne' hz he ho
  refine ⟨_,ha,?_⟩
  rw [hv,contact_corner K b hp he ho,corner_coeff]
  have heq : (if j.val % 2 = 0 then decide ((evenAxis b).eval (w ^ 2) < 0)
        else decide ((oddAxis b).eval (w ^ 2) < 0)) = s := by
    simpa only [decide_eq_true_eq] using hsgn
  rw [heq]
  change (if (s == q) then _ else _) = _
  cases v <;> simp [s]

end Alternating

/-- Narrowing even one endpoint suffices. All other intervals may be degenerate. -/
theorem hasSPR_of_proper_subbox (hn : 3 ≤ n) (hs : K.Stable)
    (hb : b ≠ 0) (hd : b.natDegree ≤ n)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w)
    (hl : K.lower ≤ J.lower) (hu : J.upper ≤ K.upper) (hne : J ≠ K) :
    J.HasSPR := by
  have hsub (a) (ha : J.Contains a) : K.Contains a :=
    ⟨ha.1,ha.2.1,fun j ↦ ⟨(hl j).trans (ha.2.2 j).1,(ha.2.2 j).2.trans (hu j)⟩⟩
  have hj : J.Stable := fun a ha ↦ hs a (hsub a ha)
  by_contra hf
  obtain ⟨h,⟨A⟩⟩ := (failure_iff_given_weak hn hj hb hd
    (fun a ha ↦ hw a (hsub a ha))).mp hf
  have hlo : J.lower = K.lower := by
    funext j
    obtain ⟨a,ha,he⟩ := A.outer_endpoint h hs hsub hw j false
    exact le_antisymm ((ha.2.2 j).1.trans_eq he) (hl j)
  have hup : J.upper = K.upper := by
    funext j
    obtain ⟨a,ha,he⟩ := A.outer_endpoint h hs hsub hw j true
    exact le_antisymm (hu j) (he.symm.trans_le (ha.2.2 j).2)
  apply hne
  cases J
  cases K
  congr

end SPR.General.Loss

