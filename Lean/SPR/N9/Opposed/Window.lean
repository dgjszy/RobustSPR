import SPR.N9.Opposed.Moment

/-!
# Scalar constraints with no interpolated polynomial
-/

namespace SPR.N9.Opposed

noncomputable section


/-- Distances measured at the right-hand contact of the pair in region three. -/
structure Window where
  n : ℝ
  b : ℝ
  p : ℝ
  K : ℝ
  Z : ℝ
  W : ℝ
  J : ℝ
  k : ℝ
  A : ℝ
  C : ℝ
  T : ℝ
  l : ℝ
  t : ℝ
  m : ℝ
  lp : 0 < l
  lT : l < T
  TA : T < A
  AC : A < C
  Ct : C < 1
  At : A < t
  tt : t < 1
  Jp : 0 < J
  JW : J < W
  WZ : W < Z
  Zp : Z < p
  pk : p < k
  kb : k < b
  bn : b < n
  nK : n < K
  m₀ : 0 ≤ m
  early : 1-m ≤ (1-t)*(1+J)*((1+n)*(1+b))
  late : (p+m)*p^3 < (p+t)*(n-p)*(b-p)*(p-J)
  fee : (1+K)*(1+Z) < (1+n)*(1+p)
  extra : (1+K)*(1+Z)*n^4 < (1+n)^3*(1+p)*(n-p)^2
  slope : 2*(A-n-b-W)+l = T+C-K-k-Z+m
  equal : ((1-A)*(1+n)*(1+b)*(1+W))^2*(1-l) =
    (1-T)*(1-C)*(1+K)*(1+k)*(1+Z)*((1-t)*(1+J)*((1+n)*(1+b)))

namespace Window

variable (h : Window)

def X := (1+h.n)*(1+h.b)
def Y := 1-1/h.X
def D := h.n+h.b-h.Y
def L := (1+h.K)*(1+h.Z)/(1+h.n)-1

theorem wp : 0 < h.W := h.Jp.trans h.JW
theorem zp : 0 < h.Z := h.wp.trans h.WZ
theorem pp : 0 < h.p := h.zp.trans h.Zp
theorem kp : 0 < h.k := h.pp.trans h.pk
theorem bp : 0 < h.b := h.kp.trans h.kb
theorem np : 0 < h.n := h.bp.trans h.bn
theorem Rp : 0 < h.K := h.np.trans h.nK
theorem tp : 0 < h.T := h.lp.trans h.lT
theorem Ap : 0 < h.A := h.tp.trans h.TA
theorem pT : 0 < h.t := h.Ap.trans h.At
theorem pC : 0 < h.C := h.Ap.trans h.AC
theorem one : h.A < 1 := h.AC.trans h.Ct
theorem pb : h.p < h.b := h.pk.trans h.kb
theorem pn : h.p < h.n := h.pb.trans h.bn
theorem Xp : 0 < h.X := mul_pos (add_pos one_pos h.np) (add_pos one_pos h.bp)
theorem big : 1 + h.b < h.X := lt_mul_of_one_lt_left (add_pos one_pos h.bp)
  (lt_add_of_pos_right _ h.np)
theorem large : 1 < h.X := (lt_add_of_pos_right _ h.bp).trans h.big
theorem Yp : 0 < h.Y := sub_pos.mpr ((div_lt_one h.Xp).mpr h.large)
theorem XY : h.X * h.Y = h.X - 1 := by
  rw [Y,mul_sub,mul_one,mul_div_cancel₀ _ h.Xp.ne']
theorem price : (1+h.n)*(1+h.L) = (1+h.K)*(1+h.Z) := by
  rw [L,add_sub_cancel,mul_div_cancel₀ _ (add_pos one_pos h.np).ne']
theorem Lp : 0 < h.L := by
  apply pos_of_mul_pos_right _ (add_pos one_pos h.np).le
  linarith only [h.price,h.nK,h.zp,mul_pos h.Rp h.zp]
theorem small : h.L < h.p := by
  apply lt_of_mul_lt_mul_left _ (add_pos one_pos h.np).le
  linarith only [h.price,h.fee]

end Window

end
end SPR.N9.Opposed

