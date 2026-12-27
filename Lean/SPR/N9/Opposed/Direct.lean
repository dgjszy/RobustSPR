import SPR.N9.Opposed.System
import SPR.N9.Opposed.First

/-!
# From the lower saturated spectrum to a single window
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)


structure Source where
  g : ℝ
  t : ℝ
  m : Weights
  form : Form L.S L.τ L.x L.y L.w g
  sample : L.Sample L.D₁ m
  offer : L.Offer m t

theorem source : Nonempty L.Source := by
  obtain ⟨m,hm⟩ := L.sample true
  obtain ⟨t,ht⟩ := hm.offer
  obtain ⟨g,hg⟩ := L.s_form
  exact ⟨⟨g,t,m,hg,hm,ht⟩⟩

namespace Source

variable {L} (R : L.Source)

def a₁ := 2*(L.left L.τ-L.right L.x-L.right L.y-L.right L.w)+L.left (-R.g)

def a₂ := L.left 0 ^ 2 + L.left L.c ^ 2 + L.right L.d ^ 2 + L.right L.j ^ 2 +
  L.right L.z ^ 2 + R.m.second (L.left 0) -
  (2*(L.left L.τ ^ 2+L.right L.x ^ 2+L.right L.y ^ 2+L.right L.w ^ 2)+L.left (-R.g)^2)

def a₃ := 2*(L.left L.τ ^ 3-L.right L.x ^ 3-L.right L.y ^ 3-L.right L.w ^ 3) +
  L.left (-R.g)^3 - (L.left 0 ^ 3 + L.left L.c ^ 3 - L.right L.d ^ 3 - L.right L.j ^ 3 -
  L.right L.z ^ 3 + R.m.third (L.left 0))

theorem read :
    R.a₁ = L.left 0 + L.left L.c - L.right L.d - L.right L.j - L.right L.z +
      R.m.first (L.left 0) ∧ Contact L.Q L.v L.len R.a₁ R.a₂ R.a₃ := by
  have h₁ := R.form.jet (L.lfac L.τu) (L.rfac L.vx) (L.rfac L.vy) (L.rfac L.vw)
  have h₂ := ((Jet.unit _ _ _ L.lzero).mul L.T_jet).mul R.sample.jet
  have neg := h₂.scale (-1)
  rw [map_neg,map_one,neg_one_mul] at neg
  have h := joint (L.ok.sheet false true) L.vpos L.Qend
    (show L.Q = L.S - -(X*L.T*L.D₁) by rw [sub_neg_eq_add,L.QS]) L.s_pos h₁ neg
  unfold a₁ a₂ a₃
  simp only [neg_sq,show ∀ a : ℝ, (-a)^3 = -a^3 from fun a ↦ by ring,sub_eq_add_neg,add_assoc]
    at h ⊢
  exact h

def window : Window where
  n := L.right L.x
  b := L.right L.y
  p := L.right L.p
  K := L.right L.d
  Z := L.right L.z
  W := L.right L.w
  J := L.right L.o
  k := L.right L.j
  A := L.left L.τ
  C := L.left L.c
  T := L.left 0
  l := L.left (-R.g)
  t := R.t
  m := R.m.first (L.left 0)
  lp := L.lpos ((neg_neg_of_pos R.form.pos).trans L.upos)
  lT := L.lmono (neg_neg_of_pos R.form.pos) L.upos
  TA := L.lmono L.τpos L.τu
  AC := L.lmono (L.τr.trans L.rc) L.cu
  Ct := L.lone L.cu
  At := R.offer.lt
  tt := R.offer.gt
  Jp := L.rplus L.vo
  JW := L.rmono L.vw L.wo
  WZ := L.rmono L.vz L.zw
  Zp := L.rmono L.vp L.pz
  pk := L.rmono L.vj (L.jm.trans L.mp)
  kb := L.rmono L.vy (L.yh.trans L.hj)
  bn := L.rmono L.vx L.xy
  nK := L.rmono L.vd L.dx
  m₀ := R.m.nonneg (L.lpos L.upos)
  early := R.offer.early
  late := R.offer.late
  fee := L.late_gap
  extra := L.charge
  slope := R.read.1
  equal := L.first_value R.form R.offer

theorem high : R.window.Cap := by
  apply le_of_mul_le_mul_left _ (L.ok.pos true L.v L.vpos)
  rw [mul_one]
  exact R.offer.identity.symm.trans_le (L.ok.width_mono true L.upos L.uv.le)

end Source

end Layout

end
end SPR.N9.Opposed

