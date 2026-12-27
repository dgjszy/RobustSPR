import SPR.N8.Stack.Outer

/-!
# Transfer of the quadratic peak cost to a larger far root
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test (l1 l2 l3 l4 h1 h2 h3 h4 exact_val val below above)

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

def rebate (b : Cell) (t : Fr) :=
  let w := radius b
  let r := if (2*rh b).valid (w+ql b) then rl b else ql b
  if decide (0 < w.d) then (w - r) / (w + t) else 1

theorem adjusted {w : ℝ} (hw : Horizontal.Test.Exact (radius b) w) (hu : F.W ≤ w) :
    ∃ r, Lo (if (2 * rh b).valid (radius b + ql b) then rl b else ql b) r ∧ r < w ∧
      Hi (part b) (r - F.q) ∧ (F.G - F.q) * (w - F.G) ≤ (r - F.q) * (w - r) := by
  split
  next hv =>
    have he := (h2.mul h.highR).check (hw.1.add h.lowQ) hv
    rcases le_total F.R F.G with hg|hg
    · exact ⟨F.G,h.lowR.weaken hg,h.hf.remote.trans_le hu,h.highPart,le_rfl⟩
    have hq : F.q < F.R := mul_lt_of_lt_one_left F.rp F.st
    refine ⟨F.R,h.lowR,h.hf.high.trans_le hu,?_,?_⟩
    · apply ((h.highR.mul (h1.sub h.sl F.st.le)).div
        (l1.sub (h.highY.mul h.highG) (Screen.dt (F := F)).le)
        (sub_pos.mpr (Screen.dt (F := F)))).weaken (sub_pos.mpr hq).le
      rw [← Scale.δ,le_div_iff₀ (sub_pos.mpr (Screen.dt (F := F)))]
      change (F.R-F.q)*(1-F.δ) ≤ _
      apply (mul_le_of_le_one_right (sub_pos.mpr hq).le (sub_le_self _ h.hf.dp.le)).trans
      rw [Scale.q]
      exact le_of_eq (by ring)
    · linarith only [mul_nonneg (sub_nonneg.mpr hg)
        (show 0 ≤ w+F.q-F.R-F.G by linarith only [he,hg])]
  · exact ⟨F.G,h.lowQ.weaken h.hf.edge.le,h.hf.remote.trans_le hu,h.highPart,le_rfl⟩

theorem cost {t : Fr} {x : ℝ} (ht : Lo t x) :
    Hi (part b * rebate b t) ((F.G - F.q) * (F.W - F.G) / (F.W + x)) := by
  have hg := F.qp.trans h.hf.edge
  have hp := hg.trans h.hf.remote
  have ha := add_pos_of_pos_of_nonneg hp ht.nn
  have he := mul_pos (sub_pos.mpr h.hf.edge) (sub_pos.mpr h.hf.remote)
  unfold rebate
  dsimp only
  split
  next hv =>
    have hd := of_decide_eq_true hv
    have hw := exact_val _ hd
    have hu := above h.highW hd
    obtain ⟨r,hr,hrw,hr₁,hr₂⟩ := h.adjusted hw hu
    have hb := add_pos_of_pos_of_nonneg (hp.trans_le hu) ht.nn
    apply (hr₁.mul ((hw.2.sub hr hrw.le).div (hw.1.add ht) hb)).weaken (div_pos he ha).le
    rw [← mul_div_assoc]
    apply le_trans _ (div_le_div_of_nonneg_right hr₂ hb.le)
    rw [div_le_div_iff₀ ha hb]
    linarith only [mul_nonneg (mul_nonneg (sub_pos.mpr h.hf.edge).le
      (add_nonneg hg.le ht.nn)) (sub_nonneg.mpr hu)]
  · apply (h.highPart.mul h1).weaken (div_pos he ha).le
    rw [div_le_iff₀ ha,mul_one]
    exact mul_le_mul_of_nonneg_left (by linarith only [hg,ht.nn]) (sub_pos.mpr h.hf.edge).le

end Inside

end Test

end
end SPR.N8.Stack
