import SPR.N9.Split.Pair
import SPR.N9.Limit.Model

/-!
# Every static physical model supplies two pairs and their two true reflected readings
-/

namespace SPR.N9.Split

noncomputable section

open Polynomial Bands SPR.General.RadiusBound

variable {d : Pattern} (M : Limit.Model d)

theorem separated (e v u : Bool) {i j : Fin 4} (h : i < j) : M.D.z e v i < M.D.z e u j := by
  apply M.bands
  unfold level
  omega

theorem first (e : Bool) : 0 ≤ M.D.z e false 0 := by
  cases e
  · exact M.z0.ge
  rw [← M.z0]
  exact (M.bands false false true false 0 0 (by decide)).le

theorem edge_factor (e v : Bool) : M.D.A e v =
    C ((M.D.A e v).coeff 4) * nodeProduct (M.D.z e v) :=
  Shift.factor (show StrictMono (M.D.z e v) from fun _ _ ↦ separated M e v v).injective
    (M.edge e v) (M.root e v)

theorem edge_eval (e v : Bool) (t : ℝ) :
    (M.D.A e v).eval t = (M.D.A e v).coeff 4 *
      ((t-M.D.z e v 0)*(t-M.D.z e v 1)*(t-M.D.z e v 2)*(t-M.D.z e v 3)) := by
  have he := congrArg (eval t) (edge_factor M e v)
  simpa only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four] using he

def source (e : Bool) : Pair where
  W := M.D.W e
  α := M.D.z e false 0
  i := M.D.z e false 1
  k := M.D.z e false 2
  n := M.D.z e false 3
  ρ := M.D.z e true 0
  π := M.D.z e true 1
  γ := M.D.z e true 2
  δ := M.D.z e true 3
  κ := (M.D.A e false).coeff 4
  μ := (M.D.A e true).coeff 4
  κp := M.top e false
  μp := M.top e true
  a0 := first M e
  ar := M.order e 0
  rs := separated M e true true (by decide)
  si := M.order e 1
  ik := separated M e false false (by decide)
  kg := M.order e 2
  gd := separated M e true true (by decide)
  dn := M.order e 3
  deg := (natDegree_sub_le ..).trans (max_le (M.edge _ _) (M.edge _ _))
  nn := M.widths e
  one := M.margin e 1 (by cases e <;> decide)
  three := M.margin e 3 (by cases e <;> decide)
  prod t := by rw [Normal.Data.W,eval_sub,edge_eval,edge_eval]

theorem zero_input : (source M false).scale.L.a = 0 := by
  change M.D.z false false 0 / M.D.z false false 1 = 0
  rw [M.z0,zero_div]

theorem same_top : (source M true).κ = 1 ∧ (source M true).μ = 1 :=
  ⟨M.monic _,M.monic _⟩

theorem zero_constant : (source M true).scale.flip.e₀ = 0 := by
  let F := source M true
  have he : F.scale.e₄ = 0 := by
    rw [Scale.e₄,F.sy,F.sz,F.sw]
    change F.p * (F.i/F.γ) * (F.i/F.δ) - F.i/F.k * (F.i/F.n) = 0
    have ha : F.κ = 1 := (same_top M).1
    have hb : F.μ = 1 := (same_top M).2
    rw [Pair.p,ha,hb]
    field_simp [F.gp.ne',F.dp.ne']
    ring
  exact (mul_eq_zero.mp (F.scale.flip₀.trans he)).resolve_left (pow_ne_zero _ F.scale.pos.ne')
end
end SPR.N9.Split

