import SPR.N9.Wide.Center
import SPR.N9.Wide.Chord

/-!
# Insert the same pair into every early test
-/
namespace SPR.N9.Wide
noncomputable section

open SPR.N8 SPR.N8.Bridge112

theorem Shape.theta (G : Geometry) : 0 < G.θ :=
  mul_pos (sub_pos.mpr ((div_lt_one G.ip).mpr G.wi))
    (add_pos zero_lt_one (mul_pos G.wp G.yp))

namespace Stage

variable (B : Stage)

theorem upper_pair :
    (B.P.s - B.P.ρ) * (B.P.s - B.P.f) <
    ((B.P.b - B.P.ρ) * (B.P.f - B.P.b)) * (B.G.i / (B.G.i - B.G.b)) *
      (B.G.w / (B.G.b - B.G.w)) := by
  have hr := B.P.re.trans B.P.eb
  have hf := B.P.bw.trans B.P.wf
  have hi := sub_pos.mpr B.P.eb
  have hw := sub_pos.mpr B.P.bw
  have hi' : B.G.i / (B.G.i - B.G.b) = (B.P.s - B.P.η) / (B.P.b - B.P.η) := by
    rw [← B.i, ← B.difference B.i B.b, mul_div_mul_left _ _ B.rp.ne']
  have hw' : B.G.w / (B.G.b - B.G.w) = (B.P.s - B.P.w) / (B.P.w - B.P.b) := by
    rw [← B.w, ← B.difference B.b B.w, mul_div_mul_left _ _ B.rp.ne']
  have h₁ : B.P.s - B.P.ρ < (B.P.b - B.P.ρ) * ((B.P.s - B.P.η) / (B.P.b - B.P.η)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hi]
    linarith only [mul_pos (sub_pos.mpr B.P.bs) (sub_pos.mpr B.P.re)]
  have h₂ : B.P.s - B.P.f < (B.P.f - B.P.b) * ((B.P.s - B.P.w) / (B.P.w - B.P.b)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hw]
    linarith only [mul_pos (sub_pos.mpr B.P.bs) (sub_pos.mpr B.P.wf)]
  rw [hi', hw', mul_right_comm (B.P.b - B.P.ρ), mul_assoc]
  exact (mul_lt_mul_of_pos_left h₂ (sub_pos.mpr (hr.trans B.P.bs))).trans
    (mul_lt_mul_of_pos_right h₁
      (mul_pos (sub_pos.mpr hf) (div_pos (sub_pos.mpr B.P.ws) hw)))

theorem upper_bound :
    B.F B.P.s < (-B.F B.P.b) * (B.G.i / (B.G.i - B.G.b)) *
      (B.G.w / (B.G.b - B.G.w)) / (1 + B.G.b * B.G.j) / (1 + B.G.b * B.Q.ζ) := by
  have hg := B.sK.trans (B.P.bk.trans B.P.kg)
  have hd := B.sj.trans_le B.P.jd
  have hj := add_pos zero_lt_one (mul_pos B.G.bp B.G.jp)
  have h₁ : (B.P.γ - B.P.s) * (1 + B.G.b * B.G.j) ≤ B.P.γ - B.P.b := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr B.sj)
    rw [mul_left_comm, show (B.P.j - B.P.s) * (1 + B.G.b * B.G.j) = B.P.j - B.P.b from by
      rw [mul_add, mul_one, ← mul_assoc, mul_right_comm, mul_comm _ B.G.j, B.j, B.b];ring]
    linarith only [mul_nonneg (sub_nonneg.mpr B.P.gj) (sub_nonneg.mpr B.P.bs.le)]
  have hz := add_pos zero_lt_one (mul_pos B.G.bp B.Q.zp)
  have h₂ : (B.P.δ - B.P.s) * (1 + B.G.b * B.Q.ζ) ≤ B.P.δ - B.P.b := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr B.sz)
    rw [mul_left_comm, show (B.z - B.P.s) * (1 + B.G.b * B.Q.ζ) = B.z - B.P.b from by
      rw [mul_add,mul_one,← mul_assoc,mul_right_comm,mul_comm _ B.Q.ζ,B.ζ,B.b]; ring]
    linarith only [mul_pos (sub_pos.mpr B.dz) (sub_pos.mpr B.P.bs)]
  have ht := (sub_pos.mpr (B.P.re.trans B.P.eb))
  have hv := mul_pos (mul_pos (mul_pos ht (sub_pos.mpr (B.P.bw.trans B.P.wf)))
    (div_pos B.G.ip (sub_pos.mpr B.G.bi))) (div_pos B.G.wp (sub_pos.mpr B.G.wb))
  have hu := mul_pos (mul_pos (sub_pos.mpr hg) hj) (mul_pos (sub_pos.mpr hd) hz)
  have hh := mul_le_mul h₁ h₂ (mul_pos (sub_pos.mpr hd) hz).le (sub_pos.mpr (B.P.bs.trans hg)).le
  rw [lt_div_iff₀ hz,lt_div_iff₀ hj]
  unfold F
  linarith only [mul_lt_mul_of_pos_right B.upper_pair hu, mul_le_mul_of_nonneg_left hh hv.le]


end Stage

namespace Stage

variable (B : Stage)



theorem low_w : B.H B.P.w =
    B.H B.P.s * (low B.G (-B.G.w) * (1 - B.Q.o * (-B.G.w))) := by
  simpa only [show B.atT (-B.G.w) = B.P.w from by rw [atT,mul_neg,B.w];ring]
    using B.axisH (-B.G.w)

theorem cost (A : B.Source) : B.G.θ * (-B.H B.P.s) < A.D B.P.w := by
  have h := A.thirdEq.symm.trans_gt B.P.Ew
  have he := pos_of_mul_pos_right h B.Tw.le
  have hh : B.G.θ ≤ low B.G (-B.G.w) := by
    have hp := sub_pos.mpr ((div_lt_one B.G.ip).mpr B.G.wi)
    unfold low Geometry.θ
    simp only [mul_neg,neg_div,sub_neg_eq_add,← sub_eq_add_neg]
    rw [mul_comm (1-_/_)]
    apply mul_le_mul_of_nonneg_right _ hp.le
    refine le_trans ?_ (le_mul_of_one_le_right
      (add_pos zero_lt_one (mul_pos B.G.Kp B.G.wp)).le
      (le_add_of_nonneg_right (mul_pos B.G.Np B.G.wp).le))
    rw [mul_comm B.G.w]
    exact add_le_add_right (mul_le_mul_of_nonneg_right B.G.yK.le B.G.wp.le) _
  rw [B.low_w] at he
  have h₀ : 0 < B.G.θ := Shape.theta B.G
  have h₁ : 1 ≤ 1 - B.Q.o * (-B.G.w) := by
    rw [mul_neg,sub_neg_eq_add]
    exact le_add_of_nonneg_right (mul_pos B.Q.op B.G.wp).le
  have hz := hh.trans (le_mul_of_one_le_right (h₀.le.trans hh) h₁)
  linarith only [he,mul_le_mul_of_nonneg_right hz B.Hneg.le]

theorem window (A : B.Source) (t : ℝ) (ht : 0 < t) (hd : B.G.d * t < 1) :
    B.G.θ * od B.G t * (1 - B.Q.ζ * t) < B.Q.Z t := by
  have hp : 0 < B.atT t := add_pos B.sp (mul_pos B.rp ht)
  have hw : B.P.w ≤ B.atT t := B.P.ws.le.trans (le_add_of_nonneg_right (mul_pos B.rp ht).le)
  have hj := mul_lt_mul_of_pos_right (B.G.jh.trans (B.G.hy.trans B.G.yd)) ht
  have ho : 0 < od B.G t := mul_pos (mul_pos (mul_pos
    (add_pos zero_lt_one (div_pos ht B.G.sp)) (sub_pos.mpr hd))
    (sub_pos.mpr (hj.trans hd))) (add_pos zero_lt_one (div_pos ht B.G.cp))
  have hz := sub_pos.mpr ((mul_lt_mul_of_pos_right B.Q.zj ht).trans (hj.trans hd))
  have hh := ((B.cost A).trans_le (A.monoD B.P.wp hw))
  have he := sub_nonneg.mp (A.weak _ hp)
  rw [B.axisT,B.axisS] at he
  apply lt_of_mul_lt_mul_left _ B.Spos.le
  refine lt_of_lt_of_le ?_ he
  rw [← B.axis A]
  linarith only [mul_lt_mul_of_pos_left hh (mul_pos B.Tpos (mul_pos ho hz))]


end Stage

namespace Stage

variable (B : Stage)



def scale := B.lead / B.S B.P.s

theorem scale_pos : 0 < B.scale := div_pos B.lp B.Spos
theorem scale_eq : B.S B.P.s * B.scale = B.lead := mul_div_cancel₀ _ B.Spos.ne'

variable (A : B.Source)

include A

theorem transfer (t : ℝ) :
    -(B.T (B.atT t) * B.H (B.atT t)) = B.S B.P.s * (od B.G t * low B.G t * B.Q.tail t) := by
  rw [B.axisT,B.axisH,← B.axis A,Tail.tail]
  ring

theorem lower (t : ℝ) :
    B.Q.Z t = od B.G t * low B.G t * B.Q.tail t +
      ev B.G t * (B.scale * B.F (B.atT t) - B.scale * A.E (B.atT t)) := by
  have h := A.eq (B.atT t)
  rw [B.upper,B.axisS,B.axisX,sub_eq_add_neg,B.transfer A] at h
  apply mul_left_cancel₀ B.Spos.ne'
  linear_combination h - ev B.G t * (B.F (B.atT t) - A.E (B.atT t)) * B.scale_eq

theorem touch :
    ev B.G (-B.G.b) * (B.scale * B.F (B.atT (-B.G.b)))+
      od B.G (-B.G.b) * low B.G (-B.G.b) * B.Q.tail (-B.G.b) = 0 := by
  have h := A.secondEq
  rw [B.upper,← B.second_node,B.axisX] at h
  apply mul_left_cancel₀ B.Spos.ne'
  rw [mul_zero,mul_add,← B.transfer A]
  linear_combination h + ev B.G (-B.G.b) * B.F (B.atT (-B.G.b)) * B.scale_eq

omit A

def readings (A : B.Source) : B.Q.Readings := by
  refine ⟨fun t => B.scale * B.F (B.atT t),fun t => B.scale * A.E (B.atT t),
    ?_,?_,B.lower A,B.touch A,?_,B.window A⟩
  · have he := A.smooth
    unfold F atT
    fun_prop
  · simp only [B.center,B.second_node]
    exact mul_le_mul_of_nonneg_left (A.monoE B.P.bp B.P.bs.le) B.scale_pos.le
  · simp only [B.center,B.second_node]
    unfold Shape.fee
    convert mul_lt_mul_of_pos_left B.upper_bound B.scale_pos using 1
    ring

theorem tests (A : B.Source) : Tests B.G B.Q.σ := by
  haveI : B.Q.toShape.Tight := B.tight
  exact joint B.Q (B.readings A) (B.early A) (B.toDistances.refined B.refined)

end Stage

end
end SPR.N9.Wide
