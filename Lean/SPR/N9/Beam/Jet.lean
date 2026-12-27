import SPR.N8.Fourth.Contact

/-!
# A two-point product with one logarithmic slope in projective coordinates
-/

namespace SPR.N9.Beam

noncomputable section


open SPR.N8.Fourth

structure Axis where
  a : ℝ
  b : ℝ
  m : ℝ
  w : ℝ
  shift : ℝ
  mp : 0 < m
  wn : w ≠ 0

/-- Normalization by a common multiplier per linear factor. -/
structure Jet (L : Axis) (n : ℕ) (f : ℝ → ℝ) (u d : ℝ) : Prop where
  at_b : L.m ^ n * f L.b = f L.a * u
  rate : Rate L.a f ((d + n * L.shift) / L.w)

namespace Jet

variable {L : Axis} {j k : ℕ} {f g : ℝ → ℝ} {u v d e : ℝ}

theorem mul (h : Jet L j f u d) (t : Jet L k g v e) :
    Jet L (j + k) (fun x => f x * g x) (u * v) (d + e) := by
  constructor
  · rw [pow_add,mul_mul_mul_comm,h.at_b,t.at_b]
    ring
  rw [Nat.cast_add,show (d + e + (j + k : ℝ) * L.shift) / L.w =
    (d + j * L.shift) / L.w + (e + k * L.shift) / L.w by ring]
  exact h.rate.mul t.rate

theorem power (h : Jet L j f u d) :
    Jet L (j + j) (fun x => f x ^ 2) (u ^ 2) (2 * d) := by
  simpa only [sq,two_mul] using h.mul h

theorem constant (r : ℝ) : Jet L 0 (fun _ => r) 1 0 := by
  constructor
  · simp
  simp only [Nat.cast_zero,zero_mul,add_zero,zero_div]
  exact Rate.constant _

theorem line {x : ℝ} (hv : L.m * (L.b - x) = (L.a - x) * u)
    (hr : L.w = (L.a - x) * (d + L.shift)) :
    Jet L 1 (fun y => y - x) u d := by
  constructor
  · rwa [pow_one]
  rw [Nat.cast_one,one_mul]
  unfold Rate
  rw [← mul_div_assoc,← hr,div_self L.wn]
  simpa using (hasDerivAt_id' L.a).sub_const x

theorem equal (hf : Jet L 8 f u d) (hg : Jet L 9 g v e)
    (h₁ : f L.a + g L.a = 0) (h₂ : f L.b + g L.b = 0)
    (hp : f L.a ≠ 0) (hm : IsLocalMin (fun z => f z + g z) L.a) :
    L.m * u = v ∧ d = e + L.shift := by
  have ha := eq_neg_of_add_eq_zero_left h₁
  have hb := eq_neg_of_add_eq_zero_left h₂
  constructor
  · apply mul_left_cancel₀ hp
    rw [mul_left_comm,← hf.at_b,← mul_assoc,← pow_succ',ha,hb]
    simpa only [mul_neg,neg_mul] using congrArg Neg.neg hg.at_b
  have he := hm.hasDerivAt_eq_zero (hf.rate.add hg.rate)
  rw [eq_neg_of_add_eq_zero_right h₁] at he
  rw [neg_mul,← sub_eq_add_neg,← mul_sub] at he
  have hs := (div_left_inj' L.wn).mp (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp))
  norm_num at hs
  linarith only [hs]

end Jet

end
end SPR.N9.Beam

