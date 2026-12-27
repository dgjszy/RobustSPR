import SPR.N9.Normal.Products

/-!
# A single positive change of frequency unit and of the two axial scales
-/

namespace SPR.N9.Units

noncomputable section

open Polynomial Bands Ratio Normal

/-- All amplitudes are chosen before any row is read. -/
structure Change where
  h : ℝ
  hp : 0 < h
  s : Bool → ℝ
  r : Bool → ℝ
  sp : ∀ e, 0 < s e
  rp : ∀ e, 0 < r e
  link : s false * r false * h = s true * r true

namespace Change

variable (M : Change) (D : Data)

def transform (a : ℝ) (p : ℝ[X]) := C a * p.comp (C M.h * X)

theorem coeff (a : ℝ) (p : ℝ[X]) (i : ℕ) :
    (M.transform a p).coeff i = a * (p.coeff i * M.h ^ i) := by
  rw [transform, coeff_C_mul, comp_C_mul_X_coeff]

theorem degree {p : ℝ[X]} {k : ℕ} (h : p.natDegree ≤ k) (a : ℝ) :
    (M.transform a p).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [M.coeff, coeff_eq_zero_of_natDegree_lt (h.trans_lt hi), zero_mul, mul_zero]

theorem read (a : ℝ) (p : ℝ[X]) (t : ℝ) :
    (M.transform a p).eval t = a * p.eval (M.h * t) := by
  simp [transform, eval_comp]

def move : Data :=
  ⟨fun e ↦ M.transform (M.s e) (D.P e), fun e u ↦ M.transform (M.r e) (D.A e u),
   fun i ↦ D.w i / M.h, fun e u k ↦ D.z e u k / M.h⟩

theorem width (e : Bool) :
    (M.move D).W e = M.transform (M.r e) (D.W e) := by
  simp [Data.W, move, transform, sub_comp, mul_sub]

theorem sheet (u v : Bool) : (M.move D).Q u v =
    M.transform (M.s false * M.r false) (D.Q u v) := by
  apply Polynomial.funext
  intro t
  rw [M.read]
  simp only [Data.Q, move, eval_add, eval_mul, eval_X, M.read]
  linear_combination -t * (D.P true).eval (M.h * t) * (D.A true v).eval (M.h * t) * M.link

theorem valid (V : D.Valid) : (M.move D).Valid := by
  have mul (t : ℝ) : M.h * (t / M.h) = t := mul_div_cancel₀ _ M.hp.ne'
  refine ⟨fun e ↦ M.degree (V.deg e) _, ?_, ?_, fun e u ↦ M.degree (V.edge e u) _,
    ?_, ?_, ?_, ?_, ?_, fun i a b ↦ div_pos (V.wpos i a b) M.hp, ?_,
    fun e u i ↦ div_pos (V.zpos e u i) M.hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [move,M.coeff]
    exact mul_pos (M.sp e) (mul_pos (V.lead _) (pow_pos M.hp _))
  · intro e
    rw [move,M.read,mul_zero]
    exact mul_pos (M.sp e) (V.start _)
  · intro e u
    rw [move,M.coeff]
    exact mul_pos (M.rp e) (mul_pos (V.top _ _) (pow_pos M.hp _))
  · intro e u
    rw [move,M.read,mul_zero]
    exact mul_pos (M.rp e) (V.initial _ _)
  · intro e i
    rw [M.width,M.coeff]
    exact mul_nonneg (M.rp e).le (mul_nonneg (V.widths e i) (pow_pos M.hp _).le)
  · intro e t ht
    rw [M.width,M.read]
    exact mul_pos (M.rp e) (V.pos e _ (mul_pos M.hp ht))
  · intro u v
    rw [M.sheet]
    refine ⟨M.degree (V.sheet u v).degree _, fun t ht ↦ ?_⟩
    rw [M.read]
    exact mul_nonneg (mul_pos (M.sp _) (M.rp _)).le
      ((V.sheet u v).nonneg _ (mul_nonneg M.hp.le ht))
  · intro e i a b h
    simp only [move, M.read, mul, V.weak e i a b h, mul_zero]
  · intro e u k
    simp only [move,M.read,mul,V.root,mul_zero]
  · intro e u f v i j h
    exact div_lt_div_of_pos_right (V.bands e u f v i j h) M.hp
  · intro e i
    exact div_lt_div_of_pos_right (V.order e i) M.hp
  · intro i j a b c
    exact div_lt_div_of_pos_right (V.mono i j a b c) M.hp
  · intro e u k i a b c h
    exact div_lt_div_of_pos_right (V.before e u k i a b c h) M.hp
  · intro e u k i a b c h
    exact div_lt_div_of_pos_right (V.after e u k i a b c h) M.hp

end Change

end
end SPR.N9.Units

