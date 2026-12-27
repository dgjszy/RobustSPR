import SPR.N9.FullCell.Debit

/-!
# One joint bound for k, δ and the gain
-/
namespace SPR.N9.FullCell
noncomputable section

open SPR.N8.Dyadic Wide
open Pane (val_le val_lt val_pos loPart hiPart ceiling min_le_of_hi lowerJoin upperJoin
  gap_sq wall_sqrt wall_bound quadraticCap denom_pos credit)

section
theorem strictCap {x y z : ℝ} {a b : ℕ} (h : Hi a x) (k : Lo b y)
    (hu : z < 1) (he : y*z < x) : z < val (cap a b) := by
  unfold SPR.N8.Dyadic.cap
  split
  · rwa [vone]
  · rename_i hb
    have hp : 0 < b := Nat.pos_of_ne_zero fun e => hb (beq_iff_eq.mpr e)
    exact lt_of_lt_of_le ((lt_div_iff₀ ((val_pos hp).trans_le k.le)).mpr
      (by rwa [mul_comm])) (h.div k hp).le

def lhs (G : Geometry) := G.amp*(1-G.z*G.H)*G.l₀*G.J
def rhsCost (G : Geometry) := G.F*G.H*(1-G.b)

theorem rhsPos (G : Geometry) : 0 < rhsCost G := mul_pos (mul_pos G.Fp G.Hp) (sub_pos.mpr G.b1)

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem left : Lo r.left (lhs G) := by
  have he : G.z*G.H < 1 :=
    (mul_lt_of_lt_one_right G.zp (show G.H < 1 by linarith only [h.muH,h.μp])).trans
      G.z1
  exact ((h.gain.mul ((h.Z.mul h.H).comp he.le)).mul h.lowL).mul h.j

theorem right : Hi r.right (rhsCost G) := h.FH.mul (h.b.comp G.b1.le)

theorem budget : G.t*G.δ < val r.budget := by
  have hu := (mul_lt_of_lt_one_right G.tpos G.δ1).trans (G.tj.trans G.J1)
  have a := (h.right.mul (h.peak.square.mul h.peak)).times 4
  have b := h.left.times 27
  norm_num only [Nat.cast_ofNat] at a b
  refine strictCap a b hu ?_
  rw [← pow_succ,← mul_assoc 4]
  exact h.scaled

theorem update {n : ℕ} (hk : Hi n G.k) : Hi (r.update n) G.k := by
  have hb := h.right.mul hk.square
  have hc := h.left.mul (h.t.mul h.d)
  have hp := mul_pos (rhsPos G) (sq_pos_of_pos G.kp)
  have hh : lhs G * (G.t*G.δ) / (rhsCost G*G.k^2) < G.P σ-G.k :=
    (div_lt_iff₀ hp).mpr (by rw [mul_comm (G.P σ-G.k)]; exact h.scaled_raw)
  exact hk.best ((h.peak.sub (hc.div hb hp) (by linarith only [G.kp,hh])).to G.kp.le
    (by linarith only [hh]))

theorem k : Hi r.k G.k :=
  h.update ((Hi.one.to G.kp.le G.kl.le).best (h.peak.to G.kp.le h.kP.le))

end Fits
end

section
theorem shift_root {X b d u y : ℝ} (hx : 0 ≤ X)
    (h : d*u+d^2*b ≤ X) (hb : 0 ≤ b)
    (hy : y^2 ≤ u^2+4*b*X) : d*(u+y) ≤ 2*X := by
  have hr : 0 ≤ 2*X-d*u := by
    linarith only [h,mul_nonneg (sq_nonneg d) hb,hx]
  have he : (d*y)^2 ≤ (2*X-d*u)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h hx,mul_le_mul_of_nonneg_left hy (sq_nonneg d)]
  have hz := (sq_le_sq₀ (abs_nonneg (d*y)) hr).mp (by rwa [sq_abs])
  linarith only [hz,le_abs_self (d*y)]

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem delta : Hi r.delta G.δ := by
  let X := r.budget
  let u := down X (unit-r.b)
  let v := down r.b X
  have hx : G.t*G.δ ≤ val X := h.budget.le
  have hn : val u ≤ val X*(1-val r.b) :=
    ((Lo.self X).mul (Lo.one.sub (Hi.self r.b) (h.b.le.trans G.b1.le))).le
  have ht : val r.b * G.δ ≤ G.t*(1-(1-val r.b)*G.δ) := by
    linarith only [G.te,mul_nonneg (mul_nonneg (sub_nonneg.mpr h.b.le) G.δp.le) (money G).le]
  have he : G.δ * val u + G.δ^2 * val r.b ≤ val X := by
    have hp : 0 ≤ 1-(1-val r.b)*G.δ := by
      linarith only [G.δ1,mul_nonneg (nn r.b) G.δp.le]
    linarith only [mul_le_mul_of_nonneg_left hn G.δp.le,mul_le_mul_of_nonneg_right ht G.δp.le,
      mul_le_mul_of_nonneg_right hx hp]
  have hy : val (root (down u u+4*v))^2 ≤ val u^2+4*val r.b*val X := by
    apply (floor_sq _).trans
    rw [vadd,vmul]
    norm_num only [Nat.cast_ofNat]
    unfold v
    linarith only [floor_prod u u,floor_prod r.b X]
  apply h.D.best
  apply ((Hi.self X).times 2).cross (Lo.self _) G.δp.le G.δ1.le
  rw [vadd,Nat.cast_ofNat]
  exact shift_root (nn _) he (nn _) hy

end Fits
end

section
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem db : Lo r.db G.D := by
  have hh := h.b.times 2
  norm_num only [Nat.cast_ofNat] at hh
  have hv := hiPart (hiPart Hi.one hh) h.lowL
  have hu : max 0 (max 0 (1-2*G.b)-G.l₀) = max 0 (1-2*G.b-G.l₀) := by
    rcases le_total 0 (1-2*G.b) with hr | hr
    · rw [max_eq_right hr]
    rw [max_eq_left hr,max_eq_left (by linarith only [G.lp'] : 0-G.l₀ ≤ 0),
      max_eq_left (by linarith only [hr,G.lp'] : 1-2*G.b-G.l₀ ≤ 0)]
  rw [hu] at hv
  have hd := G.bp.trans (d_bound G)
  unfold Geometry.D at hd ⊢
  have hp := (Lo.one.add h.lowL).square.sub hv.square
    (by linarith only [hd])
  have ha := (hp.drop (Nat.mul_div_le _ 4)).le
  rw [vmul] at ha
  norm_num only [Nat.cast_ofNat] at ha
  unfold Lo Cell.db
  linarith only [ha]

theorem factor : Lo (unit + down (unit-r.M) (quot unit r.k-unit)) (correction G) := by
  have hh := (Lo.one.div h.k G.kp).sub Hi.one ((one_le_div G.kp).mpr G.kl.le)
  apply (Lo.one.add ((h.M.comp (m₁ G)).mul hh)).to
  unfold correction
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem cost : Lo r.cost (principal G) :=
  (h.lowL.square.mul h.db).mul h.factor.square

theorem expense : Lo (down r.gain r.cost) (G.amp*principal G) := h.gain.mul h.cost

theorem affordable : down r.gain r.cost < r.allPay :=
  h.expense.lt h.allPay (first_charge h.toTests)

theorem margin : down (unit-r.I) r.top < high r.I r.pay :=
  ((h.I.comp G.i1.le).mul h.top).lt (h.I.mul h.pay) (small_charge h.toTests)

end Fits
end

section
theorem balance {G : Geometry} {σ : ℝ} (A : Tests G σ) :
    (1-G.i)*principal G ≤ G.z*(G.i*(G.H*due G σ)) := by
  have hh := mul_lt_mul_of_pos_left (first_charge A) (mul_pos G.zp G.ip)
  have he : G.z*G.i*(G.amp*principal G) = G.B^2*((1-G.i)*principal G) := by
    unfold Geometry.amp
    have hz := G.zp
    have hi := G.ip
    field_simp
  rw [he,mul_assoc G.z] at hh
  exact (le_mul_of_one_le_left (mul_pos (sub_pos.mpr G.i1) (principal_pos G)).le G.base.le).trans
    hh.le

theorem solo {G : Geometry} {σ : ℝ} (A : Tests G σ) : principal G ≤ G.i*(G.H*due G σ) := by
  apply le_of_mul_le_mul_left _ G.zp
  exact (mul_le_mul_of_nonneg_right (show G.z ≤ 1-G.i by linarith only [G.ia])
    (principal_pos G).le).trans (balance A)

theorem fraction {G : Geometry} {σ : ℝ} (A : Tests G σ) {x : ℝ} (hx : 0 ≤ x)
    (he : x ≤ principal G) : x/(x+G.z*(G.H*due G σ)) ≤ G.i := by
  rw [div_le_iff₀ (add_pos_of_nonneg_of_pos hx (mul_pos G.zp (mul_pos G.Hp (due_pos G σ))))]
  linarith only [balance A,mul_le_mul_of_nonneg_left he (sub_pos.mpr G.i1).le]
end

end
end SPR.N9.FullCell
