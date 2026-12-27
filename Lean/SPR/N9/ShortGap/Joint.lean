import SPR.N9.ShortGap.Points
import SPR.N8.Stack.Ceiling

/-!
# A positive upper endpoint retaining the dependence of the second rate on the first
-/

namespace SPR.N9.ShortGap

noncomputable section


open SPR.N8 SPR.N8.Stack SPR.N8.Certificate.Grid
open SPR.N8.Stack.Test (vl vh rl rh ql qh bl bh mh)
open SPR.N8.Horizontal.Test (l1 l2 l3 l4 h1 h2 h3 h4 val Exact exact_val below above)

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

theorem together_bound (hd : 0 < (joint b).d) :
    0 < val (joint b) ∧ F.a + F.b ≤ val (b 0).hi + val (joint b) := by
  have ha := h.pos 0 (by decide)
  let x := val (b 0).hi
  have hx : F.a ≤ x := above h.ah ha
  have hp := F.ap.trans_le hx
  have he : 0 < val (joint b) := by
    unfold joint Fr.upper at hd ⊢
    dsimp only at hd ⊢
    split at hd
    next hl =>
      rw [if_pos hl]
      exact up_pos hd
    next hl =>
      rw [if_neg hl]
      exact hp
  refine ⟨he,?_⟩
  rcases lt_or_ge x 1 with ht|ht
  · have hh := exact_val (b 0).hi ha
    have hv : Hi (vl b) (1 / x - 1) :=
      (h1.div hh.1 hp).sub l1 ((one_lt_div hp).mpr ht).le
    have hq := (h.sh.mul (h.kh.pow 2)).mul hv
    have hi := roundUp (h1.sub (l1.div (h1.add hq) (add_pos_of_pos_of_nonneg one_pos hq.nn))
      (div_le_self zero_le_one (le_add_of_nonneg_right hq.nn)))
    have hr : Hi (joint b) (max 0 (F.a + F.b - x)) := by
      apply Hi.best
      · refine hi.weaken (le_max_left _ _) (max_le hi.nn ?_)
        exact sub_le_iff_le_add'.mpr (together h.hf hx ht)
      exact h.ah.weaken (le_max_left _ _) (max_le F.ap.le
        (by linarith only [hx,h.hf.ba]))
    exact sub_le_iff_le_add'.mp ((le_max_right _ _).trans (above hr hd))
  change F.a + F.b ≤ x+_
  linarith only [ht,h.hf.ab,he]

theorem test {x : Fr} (ht : Hi x F.A) : support b x = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  simp only [support,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hp,h₁⟩,h₂⟩ := hc
  have ha := h.pos 0 (by decide)
  have hs := h.pos 2 (by decide)
  obtain ⟨hb,hx⟩ := Stack.Test.Inside.den h₂
  have ha' := above h.ah ha
  obtain ⟨hbp,hb'⟩ := h.together_bound hb
  have hx' := above ht hx
  have hsp : 0 < val (b 2).lo := div_pos (by exact_mod_cast hp)
    (by exact_mod_cast (show 0 < (b 2).lo.d from hs))
  have he := h.hf.joint _ _ _ _ ha' hb' hbp hx' hsp (below h.sl hs)
  have hs' := exact_val (b 2).lo hs
  have hh := Stack.Test.tangent_false (exact_val (b 0).hi ha) (exact_val (joint b) hb)
    (exact_val x hx) hs' (hs'.2.check l1 h₁) (by linarith only [hb',hx',h.hf.total]) he
  exact Bool.false_ne_true (hh.symm.trans h₂)

end Inside
end
end SPR.N9.ShortGap

