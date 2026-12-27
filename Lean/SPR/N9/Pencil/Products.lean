import SPR.N9.Pencil.Node

/-!
# Physical evaluations with the same four residual products
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}

namespace Node
variable (n : Node M)

open SPR.General.RadiusBound

def val (p : ℝ[X]) := p.eval n.T / n.T^4

theorem norm (t a b c d : ℝ) :
    t * ((n.T-a)*(n.T-b)*(n.T-c)*(n.T-d)) / n.T^4 =
      t * (n.B a*n.B b*n.B c*n.B d) := by
  unfold B
  have h := n.tp
  field_simp

theorem weakVal (e : Bool) :
    n.val (M.D.P e) = (M.D.P e).coeff 4 *
      (n.B (M.D.w (level e 0))*n.B (M.D.w (level e 1))*
       n.B (M.D.w (level e 2))*n.B (M.D.w (level e 3))) := by
  have ho : StrictMono (fun j ↦ M.D.w (level e j)) := by
    intro i j hij
    apply M.wm <;> unfold level <;> cases e <;> simp <;> omega
  have he := congrArg (eval n.T) (Shift.factor ho.injective (M.deg e) (M.weak e))
  simp only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four] at he
  rw [val,he,n.norm]

theorem edge (e v : Bool) :
    n.val (M.D.A e v) = (M.D.A e v).coeff 4 *
      (n.B (M.D.z e v 0)*n.B (M.D.z e v 1)*n.B (M.D.z e v 2)*n.B (M.D.z e v 3)) := by
  rw [val,edge_eval,n.norm]

theorem even :
    n.val (M.D.P false) = n.pe * ((frame M).c - n.x) := by
  rw [n.weakVal]
  change _ * (n.B (M.D.w 1)*n.B (M.D.w 3)*n.B (M.D.w 5)*n.B (M.D.w 7)) = _
  rw [n.shift _ (M.wp 7 (by decide) (by decide)),pe]
  change _ * (_ * (((frame M).c - n.x)/(frame M).c)) = _
  ring

theorem odd :
    n.val (M.D.P true) = n.po * (((frame M).r - n.x)*((frame M).s - n.x)) := by
  rw [n.weakVal]
  change _ * (n.B (M.D.w 2)*n.B (M.D.w 4)*n.B (M.D.w 6)*n.B (M.D.w 8)) = _
  rw [n.shift _ (M.wp 6 (by decide) (by decide)),n.shift _ (M.wp 8 (by decide) (by decide)),po]
  change _ * (_ * (((frame M).s - n.x)/(frame M).s) * (((frame M).r - n.x)/(frame M).r)) = _
  rw [div_mul_eq_div_div]
  ring

def fee (v : Bool) := n.val (M.D.A false v) / n.he
def oddFee (v : Bool) := n.val (M.D.A true v) / n.ho

theorem upper :
    n.fee true = ((frame M).ξ - n.x) * n.B (E M).γ := by
  rw [fee,div_eq_iff n.he_pos.ne',n.edge]
  change (E M).μ * (n.B (E M).ρ*n.B (E M).π*n.B (E M).γ*n.B (E M).δ) = _
  rw [n.shift' _ (E M).dp,he]
  change _ * (_ * (_ * ((frame M).ξ - n.x))) = _
  ring

theorem lowerH :
    n.oddFee false = ((frame M).α - n.x) * (1-n.x) := by
  rw [oddFee,div_eq_iff n.ho_pos.ne',n.edge]
  change (H M).κ * (n.B (H M).α*n.B (H M).i*(1-n.x)*n.B (H M).n) = _
  rw [show (H M).κ = 1 from (same_top M).1,n.shift' _ (H M).np,ho]
  change 1 * (_ * (_ * ((frame M).α - n.x))) = _
  ring

end Node
end
end SPR.N9.Pencil

