import SPR.N9.SecPair.Factors

/-!
# Scalar jets, clearing a factor, and translation
-/
namespace SPR.N9.SecPair
noncomputable section

@[simp] theorem const_one : const 1 = 1 := rfl
@[simp] theorem const_zero : const 0 = 0 := rfl
theorem const_add (a b : ℝ) : const (a+b) = const a + const b := by
  apply ext <;> simp
theorem const_sub (a b : ℝ) : const (a-b) = const a - const b := by
  apply ext <;> simp
theorem const_mul (a b : ℝ) : const (a*b) = const a * const b := by
  apply ext <;> simp [dot_mul]
theorem const_pow (a : ℝ) (n : ℕ) : const (a^n) = const a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,const_mul,ih]

theorem remove {F G D : Jet} (h : ∀ i, val D i ≠ 0) (e : F*D = G*D) : F = G := by
  have he := congrArg (fun t => t*D⁻¹) e
  simpa only [mul_assoc,cancel h,mul_one] using he

theorem scalar_injective {F G : Jet} {a : ℝ} (ha : a ≠ 0)
    (e : const a * F = const a * G) : F = G :=
  remove (D := const a) (fun _ => ha) (by rwa [mul_comm F,mul_comm G])

theorem shift_sub (P : Span) (a b : ℝ) :
    P.shift a - P.shift b = const (b-a) := by
  rw [Span.shift,Span.shift,const_sub]
  ring

theorem shift_add (P : Span) (a b : ℝ) :
    P.shift a = P.shift b + const (b-a) := by rw [← shift_sub]; ring

theorem val_pow (F : Jet) (n : ℕ) (i : Bool) : val (F^n) i = val F i ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,val_mul,ih]

end
end SPR.N9.SecPair
