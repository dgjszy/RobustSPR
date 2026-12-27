import SPR.N9.Pole44.Radius
import SPR.N8.Shared44.Readings

/-!
# The lower spectrum and the two quartics on one scale
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 Polynomial

namespace Frame

variable (B : Frame)

def S (t : ℝ) := B.amp*((t-B.P.x)*(t-B.P.z))^2*((t-B.P.τ)^2*B.L.val t)
def X (t : ℝ) := (B.P.r-t)*(B.P.s-t)*(B.P.h-t)*(B.P.l-t)
def F (t : ℝ) := (t-B.P.ρ)*(t-B.P.f)*(B.P.γ-t)*(B.P.δ-t)

theorem upper (t : ℝ) : B.P.E t = B.X t * B.F t := by
  unfold Bridge112.Positions.E Bridge112.Positions.A X F
  ring

/-- The even width and t times the odd width are increasing. No strict increase
is assumed. All four identities use the same first-loss witness. -/
structure Source where
  E : ℝ → ℝ
  smooth : Differentiable ℝ E
  monoE : ∀ {x y}, 0 < x → x ≤ y → E x ≤ E y
  monoD : ∀ {x y}, 0 < x → x ≤ y → x * B.P.D x ≤ y * B.P.D y
  eq : ∀ t, B.S t + B.X t * E t = B.P.E t - B.P.T t * B.P.H t
  weak : ∀ t, 0 < t → 0 ≤ B.S t - B.P.T t * B.P.D t

def atT (t : ℝ) := B.P.s+B.R*t

theorem center : B.atT 0 = B.P.s := by simp [atT]
theorem first_root : B.atT (-1) = B.P.r := by unfold atT Coord.R; ring
theorem second_node : B.atT (-B.G.b) = B.P.b := by rw [atT,mul_neg,B.b]; ring

theorem sp : 0 < B.P.s := B.P.wp.trans B.P.ws
theorem sx : B.P.s < B.P.x := B.P.sd.trans B.P.dx
theorem sy : B.P.s < B.P.z := B.sx.trans B.P.xz
theorem sh : B.P.s < B.P.h := B.sy.trans B.zy
theorem sj : B.P.s < B.P.j := B.sh.trans B.P.hj
theorem sl : B.P.s < B.P.l := B.sj.trans B.P.jl
theorem sK : B.P.s < B.P.β := B.sx.trans B.P.xb
theorem sN : B.P.s < B.P.N := B.sK.trans (B.P.bk.trans (B.P.kg.trans B.P.gn))
theorem si : B.P.η < B.P.s := B.P.ew.trans B.P.ws
theorem st : B.P.τ < B.P.s := B.P.head.trans (B.P.ra.trans (B.P.ab.trans B.P.bs))

theorem Spos : 0 < B.S B.P.s := by
  have hx := sub_ne_zero.mpr B.sx.ne
  have hy := sub_ne_zero.mpr B.sy.ne
  exact mul_pos (mul_pos B.amp_pos (sq_pos_of_ne_zero (mul_ne_zero hx hy)))
    (mul_pos (sq_pos_of_pos (sub_pos.mpr B.st)) B.pos)

theorem Tpos : 0 < B.P.T B.P.s := mul_pos
  (mul_pos (mul_pos B.sp (sub_pos.mpr B.P.sd)) (sub_pos.mpr B.sj)) (sub_pos.mpr B.P.cs)

theorem Hneg : 0 < -B.P.H B.P.s :=
  neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos (mul_pos B.P.gp (sub_pos.mpr B.sK))
    (sub_pos.mpr B.sN)) (sub_neg.mpr B.si))

theorem axis (A : B.Source) : B.P.T B.P.s * (-B.P.H B.P.s) = B.S B.P.s := by
  have h := A.eq B.P.s
  rw [B.upper,X,sub_self,mul_zero,zero_mul,zero_mul,zero_mul,zero_mul] at h
  linarith only [h]

end Frame

namespace Frame

variable (B : Frame)

def lead := B.R ^ 2 * (B.P.h - B.P.s) * (B.P.l - B.P.s)

theorem lp : 0 < B.lead :=
  mul_pos (mul_pos (sq_pos_of_pos B.rp) (sub_pos.mpr B.sh)) (sub_pos.mpr B.sl)

theorem past (t : ℝ) {x v : ℝ} (hx : B.R * x = B.P.s - v) (hp : 0 < x) :
    B.atT t - v = (B.P.s - v) * (1 + t / x) := by
  rw [atT, ← hx, mul_add, mul_one, mul_assoc, mul_div_cancel₀ _ hp.ne', hx]
  ring

theorem future (t : ℝ) {x v : ℝ} (hx : x * (v - B.P.s) = B.R) :
    v - B.atT t = (v - B.P.s) * (1 - x * t) := by
  unfold atT
  linear_combination t * hx

theorem reflect (t : ℝ) {x v : ℝ} (hx : x * (v - B.P.s) = B.R) :
    B.atT t - v = (B.P.s - v) * (1 - x * t) := by
  linarith only [B.future t hx]

theorem step (t : ℝ) : B.atT t = B.P.s * (1 + t / B.G.s) := by
  have hh := B.past t (v := 0) (B.s.trans (sub_zero _).symm) B.G.sp
  simpa using hh

theorem axisX (t : ℝ) : B.X (B.atT t) = B.lead * ev B.G t := by
  have hr : B.P.r - B.atT t = -B.R * (1 + t) := by rw [atT, Coord.R]; ring
  have hs : B.P.s - B.atT t = -B.R * t := by rw [atT]; ring
  rw [X, hr, hs, B.future t B.h, B.future t B.l]
  unfold lead ev
  ring

theorem axisT (t : ℝ) : B.P.T (B.atT t) = B.P.T B.P.s * od B.G t := by
  unfold Bridge112.Positions.T Bridge112.Positions.B od
  rw [B.future t B.d, B.future t B.j, B.past t B.c B.G.cp, B.step]
  ac_rfl

theorem axisH (t : ℝ) : B.P.H (B.atT t) = B.P.H B.P.s * low B.G t := by
  have hh : B.P.η - B.atT t = (B.P.η - B.P.s) * (1 + t / B.G.i) := by
    linarith only [B.past t B.i B.G.ip]
  unfold Bridge112.Positions.H Bridge112.Positions.M low
  rw [B.future t B.K, B.future t B.N, hh]
  ac_rfl

theorem axisS (t : ℝ) : B.S (B.atT t) = B.S B.P.s * B.Q.Z t := by
  have he : B.atT t - B.P.τ = (B.P.s - B.P.τ) * (1 + B.G.Δ * t) := by
    unfold atT
    linear_combination -t * B.δ
  rw [S, B.reflect t B.x, B.reflect t B.y, he, atT, B.scaled]
  simp only [Shape.Z, S, mul_pow, mul_assoc, mul_left_comm, mul_comm]

end Frame

namespace Frame

variable (B : Frame)

private theorem upper_pair :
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
      (B.G.w / (B.G.b - B.G.w)) / (1 + B.G.b * B.G.j) := by
  have hg := B.sK.trans (B.P.bk.trans B.P.kg)
  have hd := B.sj.trans_le B.P.jd
  have hj := add_pos zero_lt_one (mul_pos B.G.bp B.G.jp)
  have h₁ : (B.P.γ - B.P.s) * (1 + B.G.b * B.G.j) ≤ B.P.γ - B.P.b := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr B.sj)
    rw [mul_left_comm, show (B.P.j - B.P.s) * (1 + B.G.b * B.G.j) = B.P.j - B.P.b from by
      rw [mul_add, mul_one, ← mul_assoc, mul_right_comm, mul_comm _ B.G.j, B.j, B.b];ring]
    linarith only [mul_nonneg (sub_nonneg.mpr B.P.gj) (sub_nonneg.mpr B.P.bs.le)]
  have h₂ := sub_lt_sub_left B.P.bs B.P.δ
  have ht := (sub_pos.mpr (B.P.re.trans B.P.eb))
  have hv := mul_pos (mul_pos (mul_pos ht (sub_pos.mpr (B.P.bw.trans B.P.wf)))
    (div_pos B.G.ip (sub_pos.mpr B.G.bi))) (div_pos B.G.wp (sub_pos.mpr B.G.wb))
  have hu := mul_pos (mul_pos (sub_pos.mpr hg) hj) (sub_pos.mpr hd)
  have hh := mul_le_mul h₁ h₂.le (sub_pos.mpr hd).le (sub_pos.mpr (B.P.bs.trans hg)).le
  rw [lt_div_iff₀ hj]
  unfold F
  linarith only [mul_lt_mul_of_pos_right B.upper_pair hu, mul_le_mul_of_nonneg_left hh hv.le]

end Frame
end
end SPR.N9.Pole44
