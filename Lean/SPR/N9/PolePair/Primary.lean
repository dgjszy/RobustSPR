import SPR.N9.PolePair.Atom

/-!
# Combining the two separated high poles of the first summand
-/

namespace SPR.N9.PolePair

noncomputable section


variable {u v k h a b c d : ℝ}

def value (u v a b t : ℝ) := M a b t / W u v t

theorem wp {t : ℝ} (hu : t ≠ u) (hv : t ≠ v) : 0 < W u v t :=
  mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hu)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hv))

theorem principal (r s : ℝ) (hu : u < v) (hk : v < k) (hh : k < h)
    (hb : 0 < d * value u v a b h)
    (ht : d * value u v a b h * (h - u) < c * value u v a b k * (k - u)) :
    ∃ S : Atom u k h, Cut u v r s k
      (fun t ↦ c * (M a b t / (k - t)) + (-d) * (M a b t / (h - t))) S.f S.m (S.next v) := by
  have hp := Atom.Wp hu hk
  have hq := Atom.Wp hu (hk.trans hh)
  have h₁ := Cut.single (r := r) (s := s) (k := k) (p := k) (a := a) (b := b)
    (fun _ hy _ _ ↦ hy.ne') (show M a b k = value u v a b k * W u v k from
      (div_mul_cancel₀ _ hp.ne').symm)
  have h₂ := Cut.single (r := r) (s := s) (k := k) (p := h) (a := a) (b := b)
    (fun _ hy _ _ ↦ (hy.trans hh).ne') (show M a b h = value u v a b h * W u v h from
      (div_mul_cancel₀ _ hq.ne').symm)
  let m := c * value u v a b k - d * value u v a b h
  let e := d * value u v a b h * (h - k)
  have he : 0 < e := mul_pos hb (sub_pos.mpr hh)
  have hr : e < (k - u) * m := by unfold e m; linarith only [ht]
  have hm := pos_of_mul_pos_right (he.trans hr) (sub_pos.mpr (hu.trans hk)).le
  let S : Atom u k h := ⟨k,h,m,e,le_rfl,le_rfl,hm,he,hr⟩
  refine ⟨S,((h₁.scale c).plus (h₂.scale (-d))).change
    (fun _ _ _ _ ↦ rfl) ?_ ?_ ?_⟩
  · intro t ht _ _
    have h₃ := sub_pos.mpr ht
    have h₄ := sub_pos.mpr (ht.trans hh)
    simp only [Atom.f,S,e,m]
    field_simp
    ring
  · simp only [S,m]
    ring
  simp only [S,Atom.next,m,e]
  ring

end
end SPR.N9.PolePair

