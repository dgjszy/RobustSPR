import SPR.N8.TailPeak.Taylor

/-!
# Logarithmic parameters for products at the internal maximum
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

/-- Scaled logarithmic first derivative and negative logarithmic second
derivative. The definition also works on zero multiples. -/
def Log (t : ℝ) (f : ℝ → ℝ) (a b : ℝ) :=
  Jet (fun z => f (t + t * z)) (f t * a) (f t * (a ^ 2 - b))

namespace Log

variable {t a b c d : ℝ} {f g : ℝ → ℝ}

theorem mul (h : Log t f a b) (k : Log t g c d) :
    Log t (fun x => f x * g x) (a + c) (b + d) := by
  have hh := Jet.mul h k
  simp only [mul_zero,add_zero] at hh
  unfold Log
  convert hh using 1 <;> ring

theorem const (t c : ℝ) : Log t (fun _ => c) 0 0 :=
  ⟨fun _ => 0,continuous_const,fun _ => by ring⟩

theorem times (h : Log t f a b) (c : ℝ) : Log t (fun x => c * f x) a b := by
  simpa only [zero_add] using (const t c).mul h

theorem pow (h : Log t f a b) (n : ℕ) :
    Log t (fun x => f x ^ n) (n * a) (n * b) := by
  induction n with
  | zero => simpa using const t 1
  | succ n ih =>
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,pow_succ] using ih.mul h

theorem sq (h : Log t f a b) :
    Log t (fun x => f x ^ 2) (2 * a) (2 * b) := by simpa using h.pow 2

theorem line {a : ℝ} (h : a ≠ t) :
    Log t (fun x => x - a) (t / (t - a)) ((t / (t - a)) ^ 2) := by
  have := sub_ne_zero.mpr h.symm
  refine ⟨fun _ => 0,continuous_const,fun x => ?_⟩
  dsimp only
  field_simp
  ring

theorem power (ht : 0 < t) (n : ℕ) :
    Log t (fun x => x ^ n) n n := by simpa [ht.ne'] using (line ht.ne).pow n

theorem id (ht : 0 < t) : Log t (fun x => x) 1 1 := by simpa using power ht 1

end Log

end
end SPR.N8.TailPeak
