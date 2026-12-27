import SPR.N9.Across45.Outer
import SPR.N9.Opposed.Moment
import SPR.N9.Opposed.Common

/-!
# The value and all three derivatives come from identical weights
-/

namespace SPR.N9.Across45

noncomputable section

open Opposed Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)

structure Sample (W : ℝ[X]) (m : Weights) : Prop where
  jet : Jet L.v L.len W (m.first (L.left 0)) (m.second (L.left 0)) (m.third (L.left 0))
  read : ∀ z, W.eval (L.v*z) = W.eval L.v * m.atPoint z

theorem lzero : L.v * L.left 0 = L.len := by simpa using L.lfac L.upos

theorem sample (e : Bool) : ∃ m, L.Sample (L.D.W e) m := by
  have hd : (L.D.W e).natDegree ≤ 4 :=
    natDegree_sub_le _ _ |>.trans (max_le (L.ok.edge e true) (L.ok.edge e false))
  obtain ⟨m,h₁,h₂⟩ := Weights.apply_width (L.left 0) hd
    (L.ok.widths e) L.vpos (L.ok.pos e _ L.vpos)
  exact ⟨m,L.lzero ▸ h₁,h₂⟩

variable {L} {m : Weights}

theorem Sample.front (h : L.Sample L.D₁ m) :
    (1 - m.first (L.left 0)) * L.D₁.eval L.v ≤ L.D₁.eval L.u := by
  have ht := L.lone L.upos
  have hh : L.v*(1-L.left 0) = L.u := by
    rw [mul_sub,mul_one,L.lzero,len]; ring
  conv => rhs; rw [←hh,h.read]
  rw [mul_comm _ (L.D₁.eval L.v)]
  apply mul_le_mul_of_nonneg_left _ (L.ok.pos true _ L.vpos).le
  unfold Weights.first
  linarith only [m.support (sub_pos.mpr ht)]

theorem Sample.behind (h : L.Sample L.D₁ m) :
    (L.right L.p + m.first (L.left 0)) * L.D₁.eval L.v ≤ L.D₁.eval L.p * L.right L.p := by
  have hr := L.rplus L.vp
  have ht := L.lpos L.upos
  have hh : L.v*(1+L.left 0/L.right L.p) = L.p := by
    rw [mul_add,mul_one,←mul_div_assoc,L.lzero,
      show L.len / L.right L.p = L.p-L.v by unfold right; field_simp [L.dl.ne',L.vp.ne']]
    ring
  conv => rhs; lhs; rw [←hh,h.read]
  rw [mul_assoc (L.D₁.eval L.v)]
  rw [mul_comm _ (L.D₁.eval L.v)]
  apply mul_le_mul_of_nonneg_left _ (L.ok.pos true _ L.vpos).le
  have ha := mul_le_mul_of_nonneg_right
    (m.support (show 0 < 1+L.left 0/L.right L.p by positivity)) hr.le
  rw [add_sub_cancel_left,add_mul,mul_assoc,div_mul_cancel₀ _ hr.ne'] at ha
  unfold Weights.first
  linarith only [ha]

end Layout

end
end SPR.N9.Across45
