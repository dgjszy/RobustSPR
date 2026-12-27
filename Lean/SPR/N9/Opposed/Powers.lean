import SPR.N9.Opposed.Offer

/-!
# Assemble a jet from four true factors or four double contacts
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)


open Relay

variable {L} {P : ℝ[X]} {a b c d A B C' D g : ℝ}

theorem quad_jet (ha : (L.v - a) * A = L.len) (hb : (L.v - b) * B = L.len)
    (hc : (L.v - c) * C' = L.len) (hd : (L.v - d) * D = L.len) :
    Jet L.v L.len (quad a b c d) (A+B+C'+D) (A^2+B^2+C'^2+D^2) (A^3+B^3+C'^3+D^3) :=
  (((Jet.line ha).mul (Jet.line hb)).mul (Jet.line hc)).mul (Jet.line hd)

theorem Form.jet (h : Form P a b c d g) (ha : (L.v - a) * A = L.len)
    (hb : (L.v - b) * B = L.len) (hc : (L.v - c) * C' = L.len) (hd : (L.v - d) * D = L.len) :
    Jet L.v L.len P (2*(A+B+C'+D)+L.left (-g))
      (2*(A^2+B^2+C'^2+D^2)+L.left (-g)^2)
      (2*(A^3+B^3+C'^3+D^3)+L.left (-g)^3) := by
  have hg := Jet.line (L.lfac (show -g < L.u from (neg_neg_of_pos h.pos).trans L.upos))
  rw [map_neg,sub_neg_eq_add] at hg
  rw [h.identity]
  exact (quad_jet ha hb hc hd).square.mul (hg.scale _)

theorem T_jet (L : Layout) :
    Jet L.v L.len L.T (L.left L.c + -L.right L.d + -L.right L.j + -L.right L.z)
      (L.left L.c^2 + (-L.right L.d)^2 + (-L.right L.j)^2 + (-L.right L.z)^2)
      (L.left L.c^3 + (-L.right L.d)^3 + (-L.right L.j)^3 + (-L.right L.z)^3) := by
  unfold Layout.T
  rw [Shift.factor (L.ok.w_order true).injective (L.ok.deg true) (L.ok.w_zero true),
    SPR.General.RadiusBound.nodeProduct,Fin.prod_univ_four]
  exact (quad_jet (L.lfac L.cu) (L.rfac L.vd) (L.rfac L.vj) (L.rfac L.vz)).scale _

theorem P_jet (L : Layout) :
    Jet L.v L.len L.P (L.left L.r + L.left L.s + -L.right L.h + -L.right L.l)
      (L.left L.r^2 + L.left L.s^2 + (-L.right L.h)^2 + (-L.right L.l)^2)
      (L.left L.r^3 + L.left L.s^3 + (-L.right L.h)^3 + (-L.right L.l)^3) := by
  unfold Layout.P
  rw [Shift.factor (L.ok.w_order false).injective (L.ok.deg false) (L.ok.w_zero false),
    SPR.General.RadiusBound.nodeProduct,Fin.prod_univ_four]
  exact (quad_jet (L.lfac (L.rc.trans L.cu)) (L.lfac L.su)
    (L.rfac L.vh) (L.rfac L.vl)).scale _

end Layout

end
end SPR.N9.Opposed

