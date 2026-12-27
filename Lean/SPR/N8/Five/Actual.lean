import SPR.N8.Five.Normal
import SPR.N8.Five.Read

/-!
# Assembly of the common data and the two terminal conditions
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open General General.RadiusBound Middle View

variable {K : Box 8} {W : Witness K} {o b : Bool}
  {t a u v x y m p : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o b t a u v x y m p)

/-- The fifth cell touches the lower odd endpoint. The sixth touches the upper one. -/
def Touch (B : Data) (b : Bool) :=
  if b then 0 < B.H.eval B.m + B.D.eval B.m ∧ B.q B.m + B.δ * B.X B.m * B.E.eval B.m = 0
  else 0 < B.H.eval B.m ∧ B.S B.L B.m + B.δ * B.X B.m * B.E.eval B.m = 0

/-- The identities used to compare lower and upper corner polynomials. -/
structure Realized (W : Witness K) (o : Bool) (B : Data) : Prop where
  H : B.H = View.H K o false
  D : B.D = View.D K o
  E : B.E = ev o (evenWidth K)
  base : ∀ z, (View.spectrum K W.poly o false false).eval z = scale W o * B.S B.L z
  axis : ∀ z, z * (od o (oddAxis W.poly)).eval z = scale W o * B.γ * B.T z
  upper : ∀ z, (View.spectrum K W.poly o true true).eval z =
    scale W o * (B.q z + B.δ * B.X z * B.E.eval z)

theorem realize :
    ∃ B : Data, B.toLayout = place R h ∧ Realized W o B ∧ Touch B b := by
  obtain ⟨N⟩ := normal R h
  obtain ⟨hτ,ha,hu,hv,hx,hy,hp,hm⟩ := signs R h
  obtain ⟨zm,zp⟩ := last_contacts R h
  rw [N.right] at zp
  rw [← add_odd] at hu hv hp
  let B : Data := ⟨place R h,N.L,H K o false,D K o,ev o (evenWidth K),N.γ,N.δ,N.Q,N.qform,
    N.gp,N.dp,H_degree _ _ _,D_degree _ _,upperTop W o,W.odd_width o,W.even_width o,
    hτ,ha,hu,hv,hx,hy,hp,N.finish,N.odd,
    fun z hz => nonneg_of_mul_nonneg_right
      ((N.left z).symm.trans_ge (W.spectrum_nonneg _ _ _ z hz)) N.sp,
    fun z hz => nonneg_of_mul_nonneg_right
      ((N.right z).symm.trans_ge (W.spectrum_nonneg _ _ _ z hz)) N.sp,
    fun z hz => nonneg_of_mul_nonneg_right
      ((N.low z).symm.trans_ge (W.spectrum_nonneg _ _ _ z hz)) N.sp,
    (mul_eq_zero.mp zp).resolve_left N.sp.ne'⟩
  refine ⟨B,rfl,⟨rfl,rfl,rfl,N.base,N.axis,N.right⟩,?_⟩
  cases b
  · rw [N.left] at zm
    exact ⟨hm,(mul_eq_zero.mp zm).resolve_left N.sp.ne'⟩
  · rw [N.right] at zm
    rw [← add_odd] at hm
    exact ⟨hm,(mul_eq_zero.mp zm).resolve_left N.sp.ne'⟩

theorem actual :
    ∃ B : Data, B.toLayout = place R h ∧ B.E = ev o (evenWidth K) ∧ Touch B b := by
  obtain ⟨B,hp,hr,ht⟩ := realize R h
  exact ⟨B,hp,hr.E,ht⟩

end
end SPR.N8.Five
