import SPR.N9.PinCone.Surplus
import SPR.N9.PinCone.Physical

/-!
# An upper bound for the quotient at the third cubic root

The coefficient paying for the value at j is the same one that appears
in the ordinary width at every trial point between v and p.
-/
namespace SPR.N9.PinCone
open Polynomial Shift Set
noncomputable section

variable {D : Data} {J M : ℝ[X]} {w v p q : ℝ}

def reading (D : Data) (p q : ℝ) :=
  bill ((D.P true).coeff 4) (D.w 2) (D.w 4) (D.w 8) p q (D.W true)

/-- The strict loss at j is the sum of three positive Newton terms. -/
theorem upper (h : D.Valid) (hw : Pair (D.Q false false) M w v)
    (hp : Pair (D.Q false true) J p q) (hwv : w < v) (hpq : p < q)
    (hsw : D.w 4 < w) (hvh : v < D.w 6) (hjp : D.w 7 < p) (hql : q < D.w 8) :
    ∃ e : ℝ, 0 < e ∧ (∀ t ∈ Ioo v p, third w v t * e < reading D p q t) ∧
      J.eval (D.w 7) < price D true * square w v (D.w 7) +
        (D.w 6 - v) * third w v (D.w 7) * e := by
  have hj := h.mono 6 7 (by decide) (by decide) (by decide)
  have hvj := hvh.trans hj
  have hwp := hwv.trans (hvj.trans hjp)
  have hf := base h.lead hpq.le hql.le (h.widths true) (h.pos true)
  have hs := h.wpos 4 (by decide) (by decide)
  have hr := h.mono 2 4 (by decide) (by decide) (by decide)
  have hw' : w ∈ Ioo 0 p := ⟨hs.trans hsw,hwp⟩
  have hv' : v ∈ Ioo 0 p := ⟨hw'.1.trans hwv,hvj.trans hjp⟩
  have hg : ContinuousOn (ratio M p q) (Ioo 0 p) := by
    refine M.continuous.continuousOn.div ?_ (fun t ht => (regular hpq ht.2).ne')
    unfold square
    fun_prop
  obtain ⟨a,b,ha,hb,ha',ea,eb⟩ := early_steps hf (hr.trans hsw) hsw hw'
  have hf' := mul_pos (mul_pos (sub_pos.mpr (hr.trans hsw)) (sub_pos.mpr hsw)) (hf.pos hw')
  have he := common (h := D.w 6) (w := w)
    (f := fun t => (t-D.w 2)*(t-D.w 4) *
      plain ((D.P true).coeff 4) (D.w 8) p q (D.W true) t)
    hp.sheet.degree hf' ha ha' hb ea eb hg hw' hv' hwv
  have eq (t : ℝ) (ht : t ∈ Ioo 0 p) := read h hw hp hpq _ ht.2
  have same (t : ℝ) : reading D p q t = (t-D.w 2)*(t-D.w 4) *
      plain ((D.P true).coeff 4) (D.w 8) p q (D.W true) t := by
    unfold reading bill plain
    ring
  obtain ⟨e,ep,er⟩ := he (by
    intro t ht
    dsimp only
    rw [← same]
    exact eq t ht)
  refine ⟨e,ep,fun t ht => ?_,?_⟩
  · rw [same]
    exact (er t ht).1
  · rw [← top h false true,← hp.top]
    exact (er _ ⟨hvj,hjp⟩).2 hj

end
end SPR.N9.PinCone
