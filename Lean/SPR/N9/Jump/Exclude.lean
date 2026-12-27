import SPR.N9.Jump.Cube

/-!
# The polynomial test contradicts simultaneous strict negativity
-/
namespace SPR.N9.Jump
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

structure Range (d B T r w : ℝ) : Prop where
  hd : LowJet.Unit d
  hb : LowJet.Unit B
  ht : LowJet.Unit T
  hr : LowJet.Unit r
  hw : 0 ≤ w
  hu : w ≤ 2 / 3

namespace Range
variable {d B T r w : ℝ} (h : Range d B T r w)
include h

theorem cube : 0 ≤ total d B T r w := by
  have hm (i : ℕ) : LowJet.Unit (pt d B T r (3 * w / 2) 0 i) := by
    match i with
    | 0 => exact h.hd
    | 1 => exact h.hb
    | 2 => exact h.ht
    | 3 => exact h.hr
    | 4 =>
      change LowJet.Unit (3 * w / 2)
      exact ⟨by linarith only [h.hw],by linarith only [h.hu]⟩
    | 5 | _ + 6 => exact ⟨le_rfl,zero_le_one⟩
  have he : On 0 box :=
    closer (closer (closer (closer (closer (fun x hx _ => Radix.sound cube_ok x hx)))))
  have hh := he _ (fun i => (hm i).1) (fun i _ => (hm i).2)
  unfold box at hh
  refine pull (x := pt d B T r w 0) hh ?_ ?_ ?_
  · norm_num [N,value]
  · change (2:ℕ) * (3 * w / 2) = w * (3:ℕ)
    push_cast
    ring
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)

theorem edge_pos (a b : ℕ) : 0 ≤ edge a b w := by
  norm_num only [edge,N,Nat.cast_ofNat]
  have hw := h.hw
  have hh : 0 ≤ 2 - 3 * w := by linarith only [h.hu]
  positivity

theorem coeff_pos (s : Weights) : 0 ≤ coeff s T r w := by
  unfold coeff
  apply mix_nonneg h.ht <;> apply mix_nonneg h.hr <;> apply h.edge_pos

theorem pair_pos (a b c : Weights) : 0 ≤ pair d B T r w a b c := by
  simp only [pair,N,Nat.cast_one]
  have hd := h.hd.1
  have hb := h.hb.1
  have he := sub_nonneg.mpr h.hd.2
  have hf := sub_nonneg.mpr h.hb.2
  have ha := h.coeff_pos a
  have hv := h.coeff_pos b
  have hc := h.coeff_pos c
  positivity

theorem exclude (hj : j d B T r w < 0) (hq : q d B T r w < 0)
    (ha : phi d B T r w < 0) : False := by
  have h₁ : 0 < m₁ d B T r w := by
    unfold m₁
    exact add_pos_of_pos_of_nonneg (by norm_num [N]) (h.pair_pos _ _ _)
  have h₂ : 0 ≤ m₂ d B T r w := h.pair_pos _ _ _
  have h₃ : 0 ≤ m₃' d B T r w := h.pair_pos _ _ _
  apply (not_lt_of_ge h.cube)
  norm_num only [total,N,Nat.cast_ofNat]
  exact add_neg_of_neg_of_nonpos (add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg (by positivity) hj)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hq.le))
    (mul_nonpos_of_nonneg_of_nonpos h₃ ha.le)
end Range
end
end SPR.N9.Jump
