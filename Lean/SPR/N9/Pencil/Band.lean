import SPR.N9.Pencil.Fixed
import SPR.N9.Pencil.Project

/-!
# The same price and threshold on the full second even band
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}

variable (M)

theorem project {t : ℝ} (h : 0 ≤ t) (ht : t ≤ (frame M).S.y) :
    let D : Move := ⟨frame M,t,h,ht⟩
    price M * (D.p + D.S.bonus t) < D.multiplier :=
  (Move.project (M := ⟨frame M,t,h,ht⟩) (raw M))

def cap (t : ℝ) : ℝ :=
  let F := frame M
  let m := fun x : ℝ ↦ 1 - x * (t/k M)
  (H M).scale.flip.price (t/k M) * m F.α * m F.r * m F.s / (m F.c * m F.ξ)

theorem joint {t : ℝ} (hl : (E M).π < t) (hr : t < (E M).i) :
    17/12 < (tracks M).threshold ∧
    price M * (tracks M).threshold < ((H M).π-t)/((E M).i-t) * cap M t := by
  have ht := (((E M).a0.trans_lt (E M).ar).trans (E M).rs).trans hl
  obtain ⟨ha,hb⟩ := whole_band M hl hr
  have hv := div_pos (sub_pos.mpr (hr.trans (tracks M).rise)) (sub_pos.mpr hr)
  refine ⟨ha,(mul_lt_mul_of_pos_left hb (positive M)).trans ?_⟩
  rw [Tracks.amount,mul_left_comm]
  exact mul_lt_mul_of_pos_left ((move M t ht.le hr).project (raw M)) hv

def checkAt (t : ℝ) : Prop :=
  price M * (tracks M).threshold < ((H M).π-t)/((E M).i-t) * cap M t

theorem middle_rows (M : Face) : 17/12 < (tracks M).threshold ∧
    checkAt M (M.t 2) ∧ checkAt M (M.t 3) := by
  obtain ⟨ha,hb,hc⟩ := middle M
  have h := joint M ha (hb.trans hc)
  exact ⟨h.1,h.2,(joint M (ha.trans hb) hc).2⟩
end
end SPR.N9.Pencil

