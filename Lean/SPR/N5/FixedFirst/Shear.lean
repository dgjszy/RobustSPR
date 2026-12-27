import SPR.N5.FixedFirst.Parameters

/-!
# The exact price of the central gap

The two independent odd constants give bounds on m.
The middle gap contributes the nonnegative term J * g.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

def J := (K.x - K.c) / (K.c - K.p)
def b := (1 + K.J) / K.B
def j := K.b - K.A * K.J
def m := K.b * K.q - K.A * K.J * K.x
def y := 1 - K.j
def Y := K.y / K.L
def Z := (K.m + K.j - K.x - K.z) / K.L

theorem gain : 0 ≤ K.J :=
  div_nonneg (sub_nonneg.mpr K.cx) (sub_pos.mpr K.pc).le

theorem line : K.J * (K.c - K.p) = K.x - K.c :=
  div_mul_cancel₀ _ (sub_pos.mpr K.pc).ne'

theorem bp : 0 < K.b :=
  div_pos (add_pos_of_pos_of_nonneg zero_lt_one K.gain) K.Bp

theorem b_eq : K.b * K.B = 1 + K.J := div_mul_cancel₀ _ K.Bp.ne'

theorem b_le : K.b ≤ 1 + K.J := by
  rw [← K.b_eq]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left K.hb K.bp.le

theorem m_eq : K.m + K.A * K.J * K.x = K.b * K.q := by unfold m; ring

theorem fixed_m (hf : K.q = K.B * K.c * K.z) : K.m = K.x * K.z - K.J * K.r := by
  unfold m r
  rw [hf, ← mul_assoc, ← mul_assoc, K.b_eq]
  linear_combination K.z * K.line

theorem hy : 0 ≤ K.y := by
  unfold y j
  linarith only [K.b_le, mul_le_mul_of_nonneg_right K.ha K.gain]

theorem y_le : K.y ≤ 1 + K.A * K.J := by unfold y j; linarith only [K.bp]

theorem hY : 0 ≤ K.Y := div_nonneg K.hy K.hL.le
theorem YL : K.Y * K.L = K.y := div_mul_cancel₀ _ K.hL.ne'
theorem ZL : K.Z * K.L = K.m + K.j - K.x - K.z := div_mul_cancel₀ _ K.hL.ne'

theorem price : K.J * K.g ≤ K.Z * K.L := by
  have h := mul_le_mul_of_nonneg_left K.odd K.bp.le
  have hb := K.b_eq
  rw [← mul_assoc, hb, mul_add K.b, mul_one] at h
  rw [K.ZL]
  unfold j g
  linarith only [h, K.m_eq, K.line]

theorem hZ : 0 ≤ K.Z :=
  nonneg_of_mul_nonneg_left ((mul_nonneg K.gain K.hg.le).trans K.price) K.hL

theorem cost (hf : K.q = K.B * K.c * K.z) : (K.u - (K.Y + K.Z)) * K.L = K.J * K.r := by
  rw [sub_mul, add_mul, K.YL, K.ZL]
  rw [K.fixed_m hf]
  unfold u L y
  ring

theorem limit : K.Y + K.Z ≤ K.u := by
  apply le_of_mul_le_mul_right _ K.hL
  have h := mul_le_mul_of_nonneg_left K.upper K.bp.le
  rw [← mul_assoc, ← mul_assoc, K.b_eq] at h
  rw [add_mul, K.YL, K.ZL]
  unfold y u L
  have h₁ := mul_nonneg K.gain K.hr
  unfold r at h₁
  linarith only [h, K.m_eq, h₁, congrArg (fun a : ℝ ↦ K.z * a) K.line]

theorem Y_le : K.Y ≤ K.u := by linarith only [K.limit, K.hZ]

end
end SPR.N5.FixedFirst.Frame
