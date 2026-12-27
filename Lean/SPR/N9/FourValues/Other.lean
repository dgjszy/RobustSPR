import SPR.N9.FourValues.Anchors

/-!
# Fixing the opposite endpoint by the other four observations

Use a,b,m,q so that the reconstructed pencil never needs F₀.
At τ,v,x the missing width is read using H₁,H₀,H₁ respectively.
-/
namespace SPR.N9.FourValues.Site
noncomputable section
open Polynomial Shift
variable {D : Data} (u : Fin 4 → Site D) {r : ℕ} {p : Bool}

def upperF (a : Bool) :=
  cubic u * D.A false a + quartic u * D.A true true

def readF (a : Pin D r p) := quotientJet (upperF u (choice false r)) (quartic u) a.t

theorem lowerF (h : D.Valid) (ht : StrictMono fun i => (u i).t) (a : Bool) :
    C ((D.P true).coeff 4) * (upperF u a - quartic u * D.W true) =
      C (block u u).det * D.Q a false := by
  rw [upperF,mul_sub,mul_add,← mul_assoc,restore u h ht,
    ← mul_assoc (C _) (quartic u),restore_high u h,
    ← mul_assoc (C _) (quartic u),restore_high u h]
  unfold Data.Q Data.W
  ring

theorem readF_eq (h : D.Valid) (hp : 0 < (D.P false).coeff 3)
    (ht : StrictMono fun i => (u i).t) (a : Pin D r p) (hr : choice true r = false) :
    readF u a = Jet.atPoly (D.W true) a.t := by
  have e := congrArg (eval a.t) (restore_high u h)
  simp only [eval_mul,eval_C] at e
  have hn : (quartic u).eval a.t ≠ 0 :=
    right_ne_zero_of_mul (e ▸ (mul_ne_zero (positive u h hp ht).ne' (a.sign true).ne) :
      (D.P true).coeff 4 * (quartic u).eval a.t ≠ 0)
  have eq := lowerF u h ht (choice false r)
  have hz := congrArg (eval a.t) eq
  have hd := congrArg (fun f : ℝ[X] => f.derivative.eval a.t) eq
  have hf := flat h a
  rw [hr] at hf
  simp only [eval_mul,eval_C,a.zero _ _ rfl hr,mul_zero] at hz
  simp only [derivative_mul,derivative_C,eval_mul,eval_C,zero_mul,zero_add,hf,mul_zero] at hd
  exact quotientJet_eq hn ((mul_eq_zero.mp hz).resolve_left h.lead.ne')
    ((mul_eq_zero.mp hd).resolve_left h.lead.ne')

end
end SPR.N9.FourValues.Site

namespace SPR.N9.SixValues.Rows
noncomputable section
open Polynomial Shift FourValues

variable {D : Data} (R : Rows D)

def other : Fin 4 → Site D :=
  ![Site.mark R.second,Site.mark R.third,R.anchorM,Site.mark R.last]

theorem other_upper (i : Fin 4) : choice true (R.other i).cell = true := by
  fin_cases i
  · rfl
  · rfl
  · change choice true R.anchorM.cell = true
    unfold anchorM
    cases R.middle <;> exact (show choice true 6 = true from by decide)
  · exact (show choice true 7 = true from by decide)

theorem other_order : StrictMono (fun i => (R.other i).t) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact R.ab
  · exact R.bw.trans (R.wv.trans (R.vx.trans (R.xm.trans_eq R.anchor_time.symm)))
  · exact R.anchor_time.trans_lt R.mq

def firstF := Site.readF R.other R.first
def fifthF := Site.readF R.other R.fifth
def sixthF := Site.readF R.other R.sixth

theorem read_first : R.firstF = Jet.atPoly (D.W true) R.τ.t :=
  Site.readF_eq _ R.ok R.pos R.other_order R.first rfl

theorem read_fifth : R.fifthF = Jet.atPoly (D.W true) R.v.t :=
  Site.readF_eq _ R.ok R.pos R.other_order R.fifth rfl

theorem read_sixth : R.sixthF = Jet.atPoly (D.W true) R.x.t :=
  Site.readF_eq _ R.ok R.pos R.other_order R.sixth rfl

theorem τv : R.τ.t < R.v.t := R.τa.trans (R.ab.trans (R.bw.trans R.wv))

end
end SPR.N9.SixValues.Rows
