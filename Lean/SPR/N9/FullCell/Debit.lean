import SPR.N9.FullCell.Peak

/-!
# Signed slope charge and principal reserve at small i
-/
namespace SPR.N9.FullCell
noncomputable section

open SPR.N8.Dyadic Wide
open Pane (val_le val_lt val_pos loPart hiPart ceiling min_le_of_hi lowerJoin upperJoin
  gap_sq wall_sqrt wall_bound quadraticCap denom_pos credit)

section
def plus (G : Geometry) := G.δ*max 0 (1-3*G.i)/(G.i/G.b)
def minus (G : Geometry) := G.δ*G.b*max 0 (3-1/G.i)

theorem net (G : Geometry) :
    plus G - minus G = G.m*(G.t/G.i-3*G.t) := by
  have ht := G.te
  rw [G.m_eq,mul_comm] at ht
  have hi := G.ip
  have hb := G.bp
  unfold plus minus
  rcases le_total (3*G.i) 1 with h | h
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left
      (sub_nonpos.mpr ((le_div_iff₀ hi).mpr h))]
    field_simp
    linarith only [ht,congrArg (fun x => G.i*x) ht]
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right
      (sub_nonneg.mpr ((div_le_iff₀ hi).mpr h))]
    field_simp
    linarith only [ht,congrArg (fun x => G.i*x) ht]

theorem net_charge (G : Geometry) (σ : ℝ) :
    G.m*G.ψ σ ≤ max 0 (G.m*max 0 (2*G.P σ-1)+plus G-minus G) := by
  rw [add_sub_assoc,net,Geometry.ψ]
  rcases le_total (2*G.P σ+G.t/G.i-(1+3*G.t)) 0 with h | h
  · rw [max_eq_left h,mul_zero]
    exact le_max_left _ _
  · rw [max_eq_right h]
    refine le_trans ?_ (le_max_right _ _)
    linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (2*G.P σ-1)) G.mp.le]

theorem lowPenalty {i : ℝ} {a : ℕ} (h : Lo a i) (hi : 0 < i) :
    Lo (3*unit-Cell.limit 3 unit a) (max 0 (3-1/i)) := by
  have he : min 3 (1/i)*i ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hi.le).trans_eq (div_mul_cancel₀ _ hi.ne')
  have hu := ceiling Hi.one h (le_min (by norm_num : (0:ℝ) ≤ 3) (one_div_pos.mpr hi).le)
    (by simpa only [Nat.cast_ofNat] using (min_le_left 3 (1/i)) :
      min 3 (1/i) ≤ ((3:ℕ):ℝ)) he
  have ht := Lo.one.times 3
  norm_num at ht
  refine (ht.sub hu (min_le_left _ _)).to ?_
  rcases le_total 3 (1/i) with hy | hy
  · rw [min_eq_left hy,sub_self]
    exact le_max_left _ _
  · rw [min_eq_right hy]
    exact le_max_right _ _
end

section
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem base : Lo (quot (unit-r.I) r.I) ((1-G.i)/G.i) :=
  (h.I.comp G.i1.le).div h.I G.ip

theorem unitGain : Lo (quot unit r.I) G.amp := by
  apply (Lo.one.div h.I G.ip).to
  have hi := G.ip
  have hz := G.zp
  unfold Geometry.amp
  field_simp
  linarith only [G.ia,mul_pos (sub_pos.mpr G.i1) (sub_pos.mpr G.base)]

theorem shiftGain : Lo (quot (quot (unit-r.I) r.I) r.Z) G.amp := by
  apply (h.base.div h.Z G.zp).to
  unfold Geometry.amp
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ G.zp.le
  exact le_mul_of_one_le_right h.base.nn G.base.le

theorem gain : Lo r.gain G.amp := by
  apply (h.unitGain.best h.shiftGain).best
  have ha := (h.Z.comp G.z1.le).sub h.B G.ba.le
  have hu := h.h.div (h.M.mul h.highL) (mul_pos G.mp G.lp')
  exact (h.base.mul (h.R.add (hu.mul (Lo.one.add (ha.mul h.R))))).to h.toTests.gain

theorem top : Lo r.top G.top := by
  have ht := (h.Z.mul (h.t.comp (G.tj.trans G.J1).le)).comp
    (mul_le_one₀ G.z1.le (money G).le (sub_le_self _ G.tpos.le))
  have hj := (h.Z.mul (h.j.comp G.J1.le)).comp
    (mul_le_one₀ G.z1.le (sub_pos.mpr G.J1).le (sub_le_self _ G.Jpos.le))
  exact ht.mul hj

end Fits
end

section
def due (G : Geometry) (σ : ℝ) := G.δ+G.V+G.m*G.F*G.ψ σ

theorem due_pos (G : Geometry) (σ : ℝ) : 0 < due G σ :=
  add_pos_of_pos_of_nonneg (add_pos G.δp G.Vp)
    (mul_nonneg (mul_pos G.mp G.Fp).le (le_max_left _ _))

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem psi : Hi r.psi (G.m*G.ψ σ) := by
  have hi := h.i.times 3
  have hp := h.peak.times 2
  norm_num only [Nat.cast_ofNat] at hi hp
  have hu := (h.D.mul (hiPart Hi.one hi)).div h.rho
    (lt_of_lt_of_le (by decide : 0 < unit) (le_max_left _ _))
  have hl := (h.d.mul h.b).mul (lowPenalty h.i G.ip)
  have hm := (h.M.mul (hiPart hp Lo.one)).add hu
  exact (hiPart hm hl).to (mul_nonneg G.mp.le (le_max_left _ _)) (net_charge G σ)

theorem pay : Hi r.pay (due G σ) := by
  have he : due G σ = G.V+G.δ+G.m*G.ψ σ*G.F := by unfold due; ring
  rw [he]
  exact (h.e.add h.D).add (h.psi.mul h.F)

theorem allPay : Hi r.allPay (G.H*due G σ) := by
  rw [mul_comm]
  apply (h.pay.mul h.H).best
  rw [show due G σ*G.H = G.H*(G.δ+G.V)+G.m*G.ψ σ*(G.F*G.H) by unfold due; ring]
  exact (h.H.mul (h.D.add h.e)).add (h.psi.mul h.FH)

end Fits
end

section
def correction (G : Geometry) := G.m+(1-G.m)/G.k
def principal (G : Geometry) := G.l₀^2 * G.D * correction G ^ 2

theorem m₁ (G : Geometry) : G.m ≤ 1 := by
  rw [← G.m_eq]
  exact sub_le_self _ (mul_pos (sub_pos.mpr G.b1) G.δp).le

theorem correct (G : Geometry) : 1 ≤ correction G := by
  unfold correction
  have hh := le_div_self (sub_nonneg.mpr (m₁ G)) G.kp G.kl.le
  linarith only [hh]

theorem d_bound (G : Geometry) : G.b < G.D := by
  have hl : G.l₀ < 1 := by
    rw [← G.l_eq]
    exact sub_lt_self _ (mul_pos (sub_pos.mpr G.b1) (sub_pos.mpr G.J1))
  have hu : max 0 (1-2*G.b-G.l₀) ≤ 1-G.l₀ :=
    max_le (sub_pos.mpr hl).le (by linarith only [G.bp])
  have hv := pow_le_pow_left₀ (le_max_left _ _) hu 2
  unfold Geometry.D
  have hh : G.b < G.l₀ :=
    lt_add_of_pos_right _ (mul_pos (sub_pos.mpr G.b1) G.Jpos)
  linarith only [hh,hv]

theorem principal_pos (G : Geometry) : 0 < principal G :=
  mul_pos (mul_pos (sq_pos_of_pos G.lp') (G.bp.trans (d_bound G)))
    (sq_pos_of_pos (zero_lt_one.trans_le (correct G)))

theorem first_charge {G : Geometry} {σ : ℝ} (A : Tests G σ) :
    G.amp*principal G < G.H*due G σ := by
  rw [principal,← mul_assoc,← mul_assoc]
  exact A.lower

theorem small_charge {G : Geometry} {σ : ℝ} (A : Tests G σ) :
    (1-G.i)*G.top < G.i*due G σ := by
  have hu : G.g*G.b < G.H*due G σ := by
    refine lt_trans ?_ A.lower
    refine (mul_lt_mul_of_pos_left (d_bound G) G.gp).trans_le ?_
    exact le_mul_of_one_le_right (mul_pos G.gp (G.bp.trans (d_bound G))).le
      (one_le_pow₀ (correct G))
  have hc : (1-G.i)*(G.H*G.top/G.b) ≤ G.g*G.i := A.g₃
  rw [← mul_div_assoc,div_le_iff₀ G.bp] at hc
  apply lt_of_mul_lt_mul_left _ G.Hp.le
  linarith only [hc,mul_lt_mul_of_pos_left hu G.ip]
end

end
end SPR.N9.FullCell
