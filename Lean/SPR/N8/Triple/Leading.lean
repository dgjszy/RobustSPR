import SPR.N8.Twin.Coefficients
import SPR.N8.Five.Form

/-!
# Two leading coefficients of a polynomial function
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five Twin

def Leading (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) :=
  ∃ P : ℝ[X], Top P n a b ∧ ∀ t, f t = P.eval t

namespace Leading

variable {n m : ℕ} {a b c d : ℝ} {f g : ℝ → ℝ}

theorem mul (h : Leading n a b f) (k : Leading m c d g) :
    Leading (n + m + 1) (a * c) (b * c + a * d) (fun t => f t * g t) := by
  obtain ⟨P,hp,he⟩ := h
  obtain ⟨Q,hq,hf⟩ := k
  exact ⟨P*Q,hp.mul hq,by simp [he,hf]⟩

theorem scale (h : Leading n a b f) (w : ℝ) :
    Leading n (w * a) (w * b) (fun t => w * f t) := by
  obtain ⟨P,hp,he⟩ := h
  exact ⟨C w*P,hp.scale w,by simp [he]⟩

theorem add (h : Leading n a b f) (k : Leading n c d g) :
    Leading n (a + c) (b + d) (fun t => f t + g t) := by
  obtain ⟨P,hp,he⟩ := h
  obtain ⟨Q,hq,hf⟩ := k
  refine ⟨P+Q,⟨(natDegree_add_le ..).trans (max_le hp.degree hq.degree),?_,?_⟩,by simp [he,hf]⟩
  · rw [coeff_add,hp.lead,hq.lead]
  · rw [coeff_add,hp.next,hq.next]

theorem lift (h : Form n a f) : Leading n 0 a f := by
  obtain ⟨P,hp,he,hf⟩ := h
  exact ⟨P,⟨hp.trans (Nat.le_succ _),coeff_eq_zero_of_natDegree_lt
    (hp.trans_lt (Nat.lt_succ_self _)),he⟩,hf⟩

theorem eq (h : Leading n a b f) (k : Leading n c d g) (he : ∀ t, f t = g t) :
    a = c ∧ b = d := by
  obtain ⟨P,hp,h₁⟩ := h
  obtain ⟨Q,hq,h₂⟩ := k
  have hh : P = Q := Polynomial.funext (fun t => by rw [← h₁,← h₂,he])
  subst Q
  exact ⟨hp.lead.symm.trans hq.lead,hp.next.symm.trans hq.next⟩

theorem line (a : ℝ) : Leading 0 1 (-a) (fun t => t - a) :=
  ⟨_,Top.linear a,by simp⟩

theorem square (a : ℝ) : Leading 1 1 (-2 * a) (fun t => (t - a) ^ 2) :=
  ⟨_,Top.double a,by simp⟩

theorem pair (L : Pair) : Leading 1 1 (-2 * L.m) L.val :=
  ⟨_,L.leading,fun t => (L.eval t).symm⟩

end Leading

end
end SPR.N8.Triple
