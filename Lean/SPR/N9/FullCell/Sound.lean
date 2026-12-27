import SPR.N9.FullCell.Budget

/-!
# An actual chart would survive every closed split
-/
namespace SPR.N9.FullCell
noncomputable section

open SPR.N8.Dyadic Wide
open Pane (val_le val_lt val_pos loPart hiPart ceiling min_le_of_hi lowerJoin upperJoin
  gap_sq wall_sqrt wall_bound quadraticCap denom_pos credit)

section
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem halves : Fits G σ r.cut.1 ∨ Fits G σ r.cut.2 := by
  have small {a b : ℕ} (hab : a ≤ b) (hb : b ≤ unit) : (a+b)/2 ≤ unit := by omega
  unfold Cell.cut
  dsimp only
  split_ifs
  · rcases le_total G.i (val ((r.i+r.I)/2)) with e|e
    · exact Or.inl {h with I := ⟨G.ip.le,e⟩, limI := small (h.i.ok h.I) h.limI}
    · exact Or.inr {h with i := e}
  · rcases le_total G.b (val ((r.b+r.B)/2)) with e|e
    · exact Or.inl {h with B := ⟨G.bp.le,e⟩, limB := small (h.b.ok h.B) h.limB}
    · exact Or.inr {h with b := e}
  · rcases le_total G.J (val ((r.j+r.J)/2)) with e|e
    · exact Or.inl {h with J := ⟨G.Jpos.le,e⟩, limJ := small (h.j.ok h.J) h.limJ}
    · exact Or.inr {h with j := e}
  · rcases le_total G.δ (val ((r.d+r.D)/2)) with e|e
    · exact Or.inl {h with D := ⟨G.δp.le,e⟩, limD := small (h.d.ok h.D) h.limD}
    · exact Or.inr {h with d := e}
  · rcases le_total G.H (val ((r.h+r.H)/2)) with e|e
    · exact Or.inl {h with H := ⟨G.Hp.le,e⟩, limH := small (h.h.ok h.H) h.limH}
    · exact Or.inr {h with h := e}

end Fits
end

section
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem raised : Lo r.raised G.i := by
  have hp := mul_pos G.Hp (due_pos G σ)
  apply h.i.best
  have h₁ := h.cost.div h.allPay hp
  have h₂ := (Lo.self r.cost).div ((Hi.self r.cost).add (h.Z.mul h.allPay))
    (add_pos_of_nonneg_of_pos (nn _) (mul_pos G.zp hp))
  exact (h₁.to ((div_le_iff₀ hp).mpr (solo h.toTests))).best
    (h₂.to (FullCell.fraction h.toTests (nn _) h.cost.le))

theorem deposit : Lo r.deposit G.H :=
  h.h.best ((h.expense.div h.pay (due_pos G σ)).to
    ((div_le_iff₀ (due_pos G σ)).mpr (first_charge h.toTests).le))

theorem stake : Lo r.stake G.z := by
  have hp := mul_pos G.ip (mul_pos G.Hp (due_pos G σ))
  exact h.z.best ((((h.I.comp G.i1.le).mul h.cost).div (h.I.mul h.allPay) hp).to
    ((div_le_iff₀ hp).mpr (balance h.toTests)))

theorem narrow : Fits G σ r.narrow :=
  {h with
    i := h.raised, h := h.deposit, z := h.stake, D := h.delta,
    w := h.W, P := h.peak, limD := (min_le_left _ _).trans h.limD,
    limW := lt_of_le_of_lt (min_le_left _ _) h.limW}

theorem viable : r.lost = false := by
  have he := (h.t.mul h.d).le.trans_lt h.budget
  simp only [Cell.lost,Bool.or_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne,not_le]
  exact ⟨⟨⟨⟨(h.alpha.pos h.alpha_pos).ne',h.v.lt h.k G.vk⟩,vlt.mp he⟩,h.margin⟩,h.affordable⟩

theorem next : ∃ c, r.next = some c ∧ Fits G σ c := by
  have u := h.order.early
  refine ⟨_,?_,u.narrow⟩
  simp only [Cell.next,u.live,u.viable,Bool.false_or,Bool.false_eq_true,if_false]

theorem branch : ∃ c, r.branch = some c ∧ Fits G σ c := by
  obtain ⟨x,hx,ux⟩ := h.next
  obtain ⟨y,hy,uy⟩ := ux.next
  obtain ⟨c,hc,uc⟩ := uy.next
  exact ⟨c,by simp only [Cell.branch,hx,hy,hc],uc⟩

end Fits
end

section
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem survives (n : ℕ) : Cell.scan n r = false := by
  induction n generalizing r with
  | zero => exact h.live
  | succ n ih =>
    obtain ⟨p,he,hp⟩ := h.branch
    simp only [Cell.scan,he]
    rcases hp.halves with hl | hr
    · simp only [ih hl,Bool.false_and]
    · simp only [ih hr,Bool.and_false]

end Fits

namespace Cell

theorem Closed.excludes {G : Geometry} {σ : ℝ} {c : Option Cell} (tree : Closed c) :
    ∀ r, c = some r → Fits G σ r → False := by
  induction tree with
  | checked ok =>
    intro r hc h
    rw [hc,verified,h.survives] at ok
    contradiction
  | both _ _ left right =>
    intro r hc h
    obtain ⟨p,he,hp⟩ := h.branch
    rcases hp.halves with hl | hr
    · exact left _ (by rw [hc]; simp only [turn,he,Bool.false_eq_true,if_false]) hl
    · exact right _ (by rw [hc]; simp only [turn,he,if_true]) hr

end Cell

theorem refute (done : Cell.Closed (some Cell.initial)) {G : Geometry} {σ : ℝ}
    (A : Tests G σ) : False :=
  done.excludes _ rfl (Fits.initial A)
end

end
end SPR.N9.FullCell
