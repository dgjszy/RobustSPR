import SPR.N9.Pencil.Products

/-!
# Cancel only positive factors in the same contact equation
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}

namespace Node
variable (n : Node M)

theorem signal {u v : Bool} (h : (M.D.Q u v).eval n.T = 0) :
    n.val (M.D.P false)*n.val (M.D.A false u) +
      n.T * n.val (M.D.P true)*n.val (M.D.A true v) = 0 := by
  simp only [Normal.Data.Q,eval_add,eval_mul,eval_X] at h
  unfold val
  have ht := n.tp
  field_simp
  simpa only [mul_zero] using h

theorem contact {u v : Bool} (h : (M.D.Q u v).eval n.T = 0) :
    n.Q * n.x * ((frame M).c - n.x) * n.fee u +
      ((frame M).r - n.x)*((frame M).s - n.x)*n.oddFee v = 0 := by
  have hh := n.signal h
  rw [n.even,n.odd] at hh
  have ht := n.tp
  have ho := n.ho_pos
  have he := n.he_pos
  have hp := n.po_pos
  rw [Q,fee,oddFee,x]
  field_simp [(H M).kp.ne']
  unfold x at hh
  field_simp at hh
  linarith only [hh]

end Node
end
end SPR.N9.Pencil

