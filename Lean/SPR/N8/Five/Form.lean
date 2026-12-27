import Mathlib.Tactic

/-!
# Degree and coefficient bookkeeping for real polynomial functions

Bounds, including a possibly zero leading coefficient, are convenient
for forming differences of two cubics.
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

def Form (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :=
  ∃ P : ℝ[X], P.natDegree ≤ n ∧ P.coeff n = c ∧ ∀ t, f t = P.eval t

namespace Form

variable {n m : ℕ} {a b : ℝ} {f g : ℝ → ℝ}

theorem poly {P : ℝ[X]} (hp : P.natDegree ≤ n) :
    Form n (P.coeff n) (fun t => P.eval t) := ⟨P,hp,rfl,fun _ => rfl⟩

theorem sub (h : Form n a f) (k : Form n b g) : Form n (a - b) (fun t => f t - g t) := by
  obtain ⟨P,hp,rfl,he⟩ := h
  obtain ⟨Q,hq,rfl,hh⟩ := k
  exact ⟨P-Q,(natDegree_sub_le ..).trans (max_le hp hq),coeff_sub ..,by simp [he,hh]⟩

theorem add (h : Form n a f) (k : Form n b g) : Form n (a + b) (fun t => f t + g t) := by
  obtain ⟨P,hp,rfl,he⟩ := h
  obtain ⟨Q,hq,rfl,hh⟩ := k
  exact ⟨P+Q,(natDegree_add_le ..).trans (max_le hp hq),coeff_add ..,by simp [he,hh]⟩

theorem mul (h : Form n a f) (k : Form m b g) : Form (n + m) (a * b) (fun t => f t * g t) := by
  obtain ⟨P,hp,rfl,he⟩ := h
  obtain ⟨Q,hq,rfl,hh⟩ := k
  exact ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add hp hq),
    coeff_mul_add_eq_of_natDegree_le hp hq,by simp [he,hh]⟩

theorem times (h : Form n a f) (c : ℝ) : Form n (c * a) (fun t => c * f t) := by
  obtain ⟨P,hp,rfl,he⟩ := h
  exact ⟨C c*P,(natDegree_C_mul_le ..).trans hp,coeff_C_mul ..,by simp [he]⟩

theorem linear (c : ℝ) : Form 1 1 (fun t => t - c) :=
  ⟨X - C c,(natDegree_X_sub_C _).le,by simp,by simp⟩

theorem raise (h : Form n a f) (hm : n < m) : Form m 0 f := by
  obtain ⟨P,hp,_,he⟩ := h
  exact ⟨P,hp.trans hm.le,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hm),he⟩

theorem continuous (h : Form n a f) : Continuous f := by
  obtain ⟨P,_,_,he⟩ := h
  rw [funext he]
  exact P.continuous

theorem cut {x : ℝ} (h : Form (n + 1) a f) (hx : f x = 0) :
    ∃ g, Form n a g ∧ ∀ t, f t = (t - x) * g t := by
  obtain ⟨P,hp,ha,he⟩ := h
  rw [he] at hx
  obtain ⟨Q,hq⟩ := dvd_iff_isRoot.mpr (show P.IsRoot x from hx)
  subst P
  have hd : Q.natDegree ≤ n := by
    by_cases h₀ : Q = 0
    · simp [h₀]
    rw [natDegree_mul (X_sub_C_ne_zero _) h₀,natDegree_X_sub_C] at hp
    omega
  refine ⟨_,⟨Q,hd,?_,fun _ => rfl⟩,by simp [he]⟩
  rw [Nat.add_comm n,coeff_mul_add_eq_of_natDegree_le (natDegree_X_sub_C x).le hd] at ha
  simpa using ha

end Form

end
end SPR.N8.Five
