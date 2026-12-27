import SPR.N9.Transport.Pad
import SPR.N9.Transport.Reverse
import SPR.N9.Transport.First
import SPR.N9.Words.Stage

/-!
# Positive orientation for every translated intervening obstruction
-/

namespace SPR.N9.Transport

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

variable {c r : ℝ} {J : Box 9} {f : ℝ[X]} {p : Pattern}

/-- The first sign is forced on every new obstruction. We do not track
the number, multiplicity or continuity of contacts along the path. -/
theorem orientation (h : Reference K b) (hb : 0 < b.coeff 0) (hc : 0 < c)
    (hj : ∀ a, J.Contains a → trapped K c a) (S : Realization J f p) :
    p.chart = .positive := by
  refine prior S hc (cross_degree (-c) S.ref.degree h.degree (by decide))
    (old_pos S.ref hb hc) ?_ (old_zero b c) ?_
  · intro i hi
    obtain ⟨_,_,_,he,ho⟩ := (S.support.row i).physical_data (S.inside hi)
    rw [cross_eval (t := S.t i) (-c) he ho,sub_neg_eq_add]
    exact old_read h hc.le (hj _ (S.support.row i).mem) (S.pos hi).le
  intro ht
  have hn : 0 ≤ b.coeff 9 := by
    rcases le_or_gt 9 b.natDegree with h₉|h₉
    · exact (h.coeff_pos (by decide) h₉).le
    rw [coeff_eq_zero_of_natDegree_lt h₉]
  rw [cross_top S.ref.degree h.degree,ht,zero_mul,sub_zero]
  exact mul_nonneg S.ref.inner_pos.2.le hn

/-- No orientation change at first loss, including a change through either
weak endpoint. All new candidates have actual degree nine. -/
theorem layer (E : Exclusion) (R : Realization K b d) (hp : d.chart = .positive)
    (hc : 0 < c) (hl : c < start R.ref) :
    ∃ r : ℝ, ∃ hr : 0 < r, r < 1 ∧ ∃ (f : ℝ[X]) (p : Pattern),
      p ∈ E.remaining ∧ p.chart = .positive ∧
      Nonempty (Realization (box K hc.le hr.le) f p) := by
  obtain ⟨s,hs,hu,hF,⟨D⟩⟩ := first_loss K hc.le R.ref hl (fails R hp hc hl)
  have H := Reference.of_certificate (by decide) (stable R.ref hc.le hs.le hu hl) hF D
  obtain ⟨p,hm,⟨S⟩⟩ := (E.local_iff H.stable H.ne H.degree H.weak).mp hF
  have hh := orientation R.ref (R.positive_zero (by rw [hp]; rfl)) hc
    (fun _ ha ↦ trap R.ref.stable hc.le hs.le hu ha) S
  have ht : s < 1 := by
    apply lt_of_le_of_ne hu
    intro he
    subst s
    exact strong R hp hc hl H.ne H.degree H.weak
  exact ⟨s,hs,ht,_,p,hm,hh,⟨S⟩⟩

end
end SPR.N9.Transport

