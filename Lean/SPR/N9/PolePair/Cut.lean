import SPR.N9.PolePair.Cubic

/-!
# Linear calculus preserving the top two coefficients of the residual
-/

namespace SPR.N9.PolePair

noncomputable section


def Cut (u v r s k : ℝ) (f g : ℝ → ℝ) (A B : ℝ) : Prop :=
  ∃ C D, ∀ t < k, r ≠ t → s ≠ t → f t = poly A B C D t + W u v t * g t

namespace Cut

variable {u v r s k A B a b z p : ℝ} {f g F G : ℝ → ℝ}

theorem plus (h : Cut u v r s k f g A B) (h' : Cut u v r s k F G a b) :
    Cut u v r s k (fun t ↦ f t + F t) (fun t ↦ g t + G t) (A + a) (B + b) := by
  obtain ⟨C,D,h⟩ := h
  obtain ⟨c,d,h'⟩ := h'
  refine ⟨C + c,D + d,fun t ht hr hs ↦ ?_⟩
  dsimp only
  rw [h t ht hr hs,h' t ht hr hs]
  unfold poly
  ring

theorem scale (h : Cut u v r s k f g A B) (a : ℝ) :
    Cut u v r s k (fun t ↦ a * f t) (fun t ↦ a * g t) (a * A) (a * B) := by
  obtain ⟨C,D,h⟩ := h
  refine ⟨a * C,a * D,fun t ht hr hs ↦ ?_⟩
  dsimp only
  rw [h t ht hr hs]
  unfold poly
  ring

theorem change (h : Cut u v r s k f g A B) (hf : ∀ t < k, r ≠ t → s ≠ t → f t = F t)
    (hg : ∀ t < k, r ≠ t → s ≠ t → g t = G t) {a b : ℝ} (ha : A = a) (hb : B = b) :
    Cut u v r s k F G a b := by
  subst a b
  obtain ⟨C,D,h⟩ := h
  exact ⟨C,D,fun t ht hr hs ↦ by rw [← hf t ht hr hs,← hg t ht hr hs,h t ht hr hs]⟩

theorem single (hp : ∀ t < k, r ≠ t → s ≠ t → p ≠ t) (he : M a b p = z * W u v p) :
    Cut u v r s k (fun t ↦ M a b t / (p - t)) (fun t ↦ z / (p - t)) z
      (z * (p - 2 * u - 2 * v)) := by
  obtain ⟨C,D,h⟩ := rem_poly a b u v p z
  refine ⟨C,D,fun t ht hr hs ↦ ?_⟩
  have h₀ := sub_ne_zero.mpr (hp t ht hr hs)
  dsimp only
  rw [simple _ _ _ _ _ _ he t,← h]
  field_simp

end Cut
end
end SPR.N9.PolePair

