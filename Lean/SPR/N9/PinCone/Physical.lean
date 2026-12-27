import SPR.N9.PinCone.Pairs
import SPR.N9.PinCone.Early
import SPR.N9.PinCone.Bill

/-!
# Four actual rows determine a strictly increasing divided difference

All positions are in the original chart. Both spectra retain their actual
leading coefficients. The physical argument works with either shifted end.
-/
namespace SPR.N9.PinCone
open Polynomial Shift Set
noncomputable section
variable {D : Data} {w v p q : ℝ} {J M : ℝ[X]}

def ratio (M : ℝ[X]) (p q t : ℝ) := M.eval t / square p q t

theorem regular (hpq : p < q) {t : ℝ} (ht : t < p) : 0 < square p q t :=
  sq_pos_of_ne_zero (mul_pos_of_neg_of_neg (sub_neg.mpr ht)
    (sub_neg.mpr (ht.trans hpq))).ne'

theorem read (h : D.Valid) (hw : Pair (D.Q false false) M w v)
    (hp : Pair (D.Q false true) J p q) (hpq : p < q) (t : ℝ) (ht : t < p) :
    J.eval t = (D.w 6 - t) * bill ((D.P true).coeff 4)
      (D.w 2) (D.w 4) (D.w 8) p q (D.W true) t + square w v t * ratio M p q t := by
  have eq := split D t
  rw [hp.read,hw.read,h.hi_eval] at eq
  have h₁ := sub_pos.mpr ht
  have h₂ := sub_pos.mpr (ht.trans hpq)
  have e : square p q t = ((p-t)*(q-t))^2 := by unfold square; ring
  rw [e] at eq
  rw [bill,ratio,e]
  apply mul_left_cancel₀ (sq_pos_of_ne_zero (mul_pos h₁ h₂).ne').ne'
  rw [eq,mul_add,mul_left_comm _ (D.w 6-t),
    mul_div_cancel₀ _ (sq_pos_of_ne_zero (mul_pos h₁ h₂).ne').ne',
    mul_left_comm _ (square w v t),mul_div_cancel₀ _ (sq_pos_of_ne_zero (mul_pos h₁ h₂).ne').ne']
  ring

/-- The same slope function controls all evaluations, including each removed point. -/
def Rising (D : Data) (M : ℝ[X]) (p q : ℝ) : Prop :=
  ∃ c u, price D true < c ∧ Strong 0 p u ∧
    ∀ t ∈ Ioo 0 p, ratio M p q t = c + (t - D.w 6) * u t

theorem rising (h : D.Valid) (hw : Pair (D.Q false false) M w v)
    (hp : Pair (D.Q false true) J p q) (hpq : p < q) (hql : q < D.w 8)
    (hw' : w ∈ Ioo (D.w 4) p) (hv' : v ∈ Ioo (D.w 4) p) : Rising D M p q := by
  have hf := base h.lead hpq.le hql.le (h.widths true) (h.pos true)
  have hs := h.wpos 4 (by decide) (by decide)
  have hr := h.mono 2 4 (by decide) (by decide) (by decide)
  have hg : ContinuousOn (ratio M p q) (Ioo 0 p) := by
    refine M.continuous.continuousOn.div ?_ (fun t ht => (regular hpq ht.2).ne')
    unfold square
    fun_prop
  unfold Rising
  rw [← top h false true,← hp.top]
  refine early hp.sheet.degree hf (hr.trans hw'.1) hw'.1 hg
    ⟨hs.trans hw'.1,hw'.2⟩ ⟨hs.trans hv'.1,hv'.2⟩ ?_
  intro t ht
  rw [read h hw hp hpq _ ht.2,bill,plain,square]
  ring

end
end SPR.N9.PinCone
