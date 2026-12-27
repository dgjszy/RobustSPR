import SPR.N9.Initial.Quotient
import SPR.N8.Head11.Read

/-!
# The contact identity after translating the same weak even block
-/

namespace SPR.N9.Initial

noncomputable section

open Polynomial Bands Ratio
open SPR.N9.Spur (Source)

variable (B : Source true) (b : Shift.Pin B.D 2 true)


open SPR.N8
open SPR.N8.Twin (Pair)
open SPR.N8.Five (Layout)

/-- Both early rows use the same scalar, residual and original width. -/
def Read (B : Source true) (L : Pair) (δ t : ℝ) :=
  B.ν * B.layout.S L (t - B.ε) =
    -(δ * (B.D.P true).eval t * (B.D.W true).eval t)

theorem read_at {F : Spur.Data} (hf : F.toLayout = B.layout) (he : F.E = B.E)
    (hs : ∀ t, (taylor B.ε (B.D.Q true true)).eval t =
      B.S.coeff 8 * (F.S F.L t + F.δ * F.X t * F.E.eval t))
    {i : Bool} (q : Shift.Pin B.D 2 i) : Read B F.L F.δ q.t := by
  have hh := Origin.moved (B.D.Q true true) B.ε q.t
  rw [hs,q.zero true true (by decide) (by decide)] at hh
  have h := (mul_eq_zero.mp hh).resolve_left B.pos.ne'
  rw [he,Source.E,Origin.moved,hf] at h
  have hp := B.hi_mul (q.t - B.ε)
  rw [sub_add_cancel] at hp
  unfold Read
  rw [hp]
  linear_combination B.ν * h

variable {L : Pair} {δ : ℝ}

theorem base (hd : 0 < δ) (ha : Read B L δ B.a) (hb : Read B L δ b.t) :
    changeLog (B.layout.S L (B.a - B.ε)) (B.layout.S L (b.t - B.ε)) =
      growth B.a b.t (B.D.P true) + growth B.a b.t (B.D.W true) := by
  have hp : 0 < B.ν := B.valid.lead
  have he := B.valid.pos true _ B.early.pos
  have h₁ := (B.early.sign true).ne
  have h₂ := (b.sign true).ne
  have hu := mul_ne_zero hd.ne' h₁
  have hv := mul_ne_zero hd.ne' h₂
  have ht := Wp B b
  unfold Read at ha hb
  have h₃ := (mul_ne_zero_iff.mp (ha.symm ▸
    neg_ne_zero.mpr (mul_ne_zero hu he.ne') : B.ν * B.layout.S L (B.a - B.ε) ≠ 0)).2
  have h₄ := (mul_ne_zero_iff.mp (hb.symm ▸
    neg_ne_zero.mpr (mul_ne_zero hv ht.ne') : B.ν * B.layout.S L (b.t - B.ε) ≠ 0)).2
  have hh := change_mul hp.ne' hp.ne' h₃ h₄
  rw [ha,hb,change_neg,change_mul hu hv he.ne' ht.ne',change_mul hd.ne' hd.ne' h₁ h₂] at hh
  simp only [changeLog,sub_self,zero_add] at hh
  exact hh.symm

end
end SPR.N9.Initial

