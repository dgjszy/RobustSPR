import SPR.N9.Pencil.Equation
import SPR.N9.Pencil.Charge

/-!
# The four signed charges with their actual two corners
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}

namespace Node
variable (n : Node M)

variable {q : ℝ}

theorem high_odd {u : Bool} (h : (M.D.Q u true).eval n.T = 0) :
    n.Q * n.x * ((frame M).c - n.x) * n.fee u * (frame M).eps n.x +
    ((frame M).r - n.x) * ((frame M).s - n.x) *
      ((frame M).S.p * ((frame M).ρ - n.x) * ((frame M).π - n.x)) = 0 := by
  rw [← n.upperH,← mul_assoc _ (n.oddFee true),← add_mul,n.contact h,zero_mul]

theorem first_row (he : n.x = (frame M).a) (h : (M.D.Q false false).eval n.T = 0)
    (hl : q ≤ n.Q) :
    q * (frame M).A * ((frame M).c - (frame M).a) ≤
      ((frame M).r - (frame M).a) * ((frame M).s - (frame M).a) := by
  have hg : n.x < (frame M).η := he.trans_lt
    ((frame M).ab.trans ((frame M).br.trans (frame M).re))
  rw [Frame.A,← he]
  refine n.single (he.trans_lt ((frame M).ab.trans (frame M).bi)) hl
    (sub_pos.mpr (he.trans_lt ((frame M).ab.trans (frame M).bc)))
    (sub_nonneg.mpr hg.le) (n.low_fee hg) ((frame M).aa.trans_eq he.symm) ?_
  have hh := n.contact h
  rw [n.lowerH] at hh
  linarith only [hh]

theorem second_row (he : n.x = (frame M).b) (h : (M.D.Q false true).eval n.T = 0)
    (hl : q ≤ n.Q) :
    q * (frame M).B * ((frame M).c - (frame M).b) ≤
      ((frame M).b - (frame M).r) * ((frame M).s - (frame M).b) := by
  have hg := he.trans_lt ((frame M).br.trans (frame M).re)
  rw [Frame.B,← he]
  refine n.charge (he.trans_lt (frame M).bi) hl (sub_pos.mpr (he.trans_lt (frame M).bc))
    (mul_pos (mul_pos (frame M).S.gain (sub_pos.mpr (he.trans_lt (frame M).br)))
      (sub_pos.mpr (he.trans_lt (frame M).bx))) (sub_nonneg.mpr hg.le) (n.low_fee hg)
    n.eps_pos ?_
  linarith only [n.high_odd h]

theorem third_row (he : n.x = (frame M).u) (h : (M.D.Q true true).eval n.T = 0)
    (hl : q ≤ n.Q) :
    q * (frame M).U * ((frame M).u - (frame M).c) ≤
      ((frame M).u - (frame M).r) * ((frame M).s - (frame M).u) := by
  have hp := (frame M).pu.trans_eq he.symm
  have hg := (frame M).xp.trans hp
  rw [Frame.U,← he]
  refine n.charge (he.trans_lt (frame M).ui) hl (sub_pos.mpr ((frame M).cu.trans_eq he.symm))
    (mul_pos (mul_pos (frame M).S.gain (sub_pos.mpr ((frame M).S.L.rs.trans hp)))
      (sub_pos.mpr hp)) (sub_nonneg.mpr hg.le) (n.high_fee hg) n.eps_pos ?_
  linarith only [n.high_odd h]

theorem fourth_row (he : n.x = (frame M).v) (h : (M.D.Q true false).eval n.T = 0)
    (hl : q ≤ n.Q) :
    q * (frame M).V * ((frame M).v - (frame M).c) ≤
      ((frame M).v - (frame M).r) * ((frame M).v - (frame M).s) := by
  have hu := (frame M).uv.trans_eq he.symm
  have hg := (frame M).xp.trans ((frame M).pu.trans hu)
  rw [Frame.V,← he]
  refine n.single (he.trans_lt (frame M).last) hl (sub_pos.mpr ((frame M).cu.trans hu))
    (sub_nonneg.mpr hg.le)
    (n.high_fee hg) ((frame M).aa.trans ((frame M).ab.trans ((frame M).bu.trans hu))) ?_
  have hh := n.contact h
  rw [n.lowerH] at hh
  linarith only [hh]

end Node
end
end SPR.N9.Pencil

