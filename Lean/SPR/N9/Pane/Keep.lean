import SPR.N9.Pane.Floor
import SPR.N9.Pane.Principal
import SPR.N9.Pane.Delta

/-!
# All coordinates survive a round of joint estimates
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44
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
    (h₂.to (Pane.fraction h.toTests (nn _) h.cost.le))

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
end SPR.N9.Pane
