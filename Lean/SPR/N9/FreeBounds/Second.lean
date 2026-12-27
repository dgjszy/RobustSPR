import SPR.N9.FreeBounds.Room
import SPR.N9.FreeBounds.Product
import SPR.N9.FreeBounds.Spread

/-!
# Sound enclosures for the shared third root, spread and width
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

structure Second (p : Gaps) (t : FreeUnit.Chart) : Prop where
  kap : t.κ ≤ val p.kap
  h : t.H ≤ val p.h
  AA : val p.AA ≤ t.A
  AAp : 1 / 4 ≤ val p.AA
  ds : val p.ds ≤ t.Pₐ
  dsp : 0 < val p.ds
  spread : 1 + t.H * t.coeff ≤ val p.spread
  s : val p.s ≤ t.S
  B : t.b ≤ val p.B
  Bu : val p.B ≤ 1
  beta : val p.beta ≤ t.β
  Beta : t.β ≤ val p.Beta
  G : t.G ≤ val p.G
  X : t.ξ ≤ val p.X
  Xu : val p.X ≤ 1

variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps}

theorem second (h : Fits v t) (r : First f t) : Second (gaps v f) t := by
  have ha := lower_third h r
  have hb := upper_b h r
  have he := (prod_lower h.b r.e).trans_eq t.bE
  refine ⟨kappa h r,h_upper h r,ha,third_quarter v r,?_,spread_pos v r,
    spread_upper h r,lower_s h r,hb,?_,he,?_,upper_G h r,?_,?_⟩
  · exact addL (addL (sqL ha) (prod_lower ha h.x)) (sqL h.x)
  · exact (left _ _).trans ((left _ _).trans h.Bu)
  · exact upper_lo (t.bE.symm.trans_le (prod_upper hb r.E t.Ep.le))
      ((le_sub_iff_add_le'.mpr t.βξ.le).trans (diff_upper r.I h.x))
  · exact upper_lo h.X ((le_sub_iff_add_le.mpr t.βξ.le).trans (diff_upper r.I he))
  · exact (left _ _).trans h.Xu

theorem pass_second (h : Fits v t) (r : First f t) (u : Second p t) :
    passGaps v f p = true := by
  simp only [passGaps,Bool.and_eq_true,and_assoc]
  exact ⟨fit u.s h.S,below_one (u.s.trans_lt t.so),fit h.b u.B,
    strict ((addL u.beta h.x).trans_lt (by linarith only [t.βξ] : t.β + t.ξ < t.i)) r.I,
    fit h.x u.X,fit r.w r.W⟩


end SPR.N9.FreeBounds
end
