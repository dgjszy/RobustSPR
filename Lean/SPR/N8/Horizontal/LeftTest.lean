import SPR.N8.Horizontal.Peaks
import SPR.N8.Horizontal.InteriorBounds
import SPR.N8.Horizontal.Blend

/-!
# The quartic lower bound throughout the compactified interval
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test


theorem unit {a : Fr} (h : 0 < (1 / (1 + a)).d) : val (1 / (1 + a)) ≤ 1 := by
  rw [val,div_le_one (by exact_mod_cast h : (0:ℝ) < (1/(1+a)).d)]
  change ((1*(1*a.d):ℕ):ℝ) ≤ ((1*(1*a.d+a.n*1):ℕ):ℝ)
  exact_mod_cast Nat.mul_le_mul_left 1 (Nat.le_add_right _ _)

theorem mix_bound {a b : Fr} {l t : ℝ} (hl : Lo a l) (ht : Hi b t)
    (hu : l ≤ 1) (hv : t ≤ 1) :
    Lo (1 - (1 - a) * b) (mix l t) :=
  l1.sub ((h1.sub hl hu).mul ht) (mul_le_one₀ (sub_le_self _ hl.nn) ht.nn hv)

theorem blend {X Y v t u : ℝ} (hs : X + Y = 1) (he : t * X + u * Y = v) (l : ℝ) :
    mix l t * X + mix l u * Y = mix l v := by
  unfold mix
  linarith only [hs,congrArg (fun a => (1-l)*a) he]

theorem positive {a b : ℕ} : 0 < a * b ↔ 0 < a ∧ 0 < b := by
  simp only [Nat.pos_iff_ne_zero,mul_ne_zero_iff]

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h in
theorem left_ok (i : Bool) : left i b = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  simp only [left,Bool.and_eq_true,decide_eq_true_eq,positive] at he
  obtain ⟨⟨⟨⟨ht,hu⟩,hl⟩,hv⟩,hc⟩ := he
  obtain ⟨lp,lt,_⟩ := location F.at' i
  have h₁ := h.loc_low i
  have h₂ := h.loc_high i
  have hg := h.peak_bound h₁ h₂ lt.le hl hv
  have hh : Hi (if i then 9/2 else 4) (factor i) := by
    cases i
    · exact h4
    · exact h9.div l2 (by norm_num)
  have hj := h1.sub (h.el.mul h₁) ((mul_le_of_le_one_right F.ep.le lt.le).trans F.et.le)
  have hcost := (((hh.mul h₂).mul (hj.pow 2)).mul hg)
  have hr := l1.sub h.discount_hi F.loss_one
  have hw := hr.mul h₁
  have hw' := mul_le_one₀ (sub_le_self _ F.loss_nn) lp.le lt.le
  have t := below h.near_lo ht
  have u := above h.far_hi hu
  have t₁ := exact_val _ ht
  have u₁ := exact_val _ hu
  have t₂ := t.trans F.v_le
  have u₂ := unit hu
  obtain ⟨X,Y,hx,hy,hs,hv₁⟩ := line t u
  have hb := quartic_test hcost (h1.sub t₁.1 t₂) (h1.sub u₁.1 u₂)
    (mix_bound h₁ t₁.2 lt.le t₂) (mix_bound h₁ u₁.2 lt.le u₂)
    (mix_bound hw t₁.2 hw' t₂) (mix_bound hw u₁.2 hw' u₂)
    hx hy hs hc
  rw [blend hs hv₁,blend hs hv₁,show (1-val (near b))*X+(1-val (far b))*Y = 1-F.v₀ by
    linarith only [hs,hv₁]] at hb
  exact (F.left_test i _ rfl).not_ge hb

end Inside

end Test

end
end SPR.N8.Horizontal
