import SPR.N9.PolePair.Cut

/-!
# Strictly positive grouped residues for paired and coincident poles
-/

namespace SPR.N9.PolePair

noncomputable section


structure Atom (u k h : ℝ) where
  p : ℝ
  q : ℝ
  m : ℝ
  b : ℝ
  kp : k ≤ p
  hq : h ≤ q
  mp : 0 < m
  bp : 0 < b
  gap : b < (p - u) * m

namespace Atom
variable {u k h v r s p q a b c : ℝ}

def f (S : Atom u k h) (t : ℝ) := S.m / (S.p - t) + S.b / ((S.p - t) * (S.q - t))

def next (S : Atom u k h) (v : ℝ) := S.m * (S.p - 2 * u - 2 * v) - S.b

theorem Wp (hu : u < v) (hp : v < p) : 0 < W u v p :=
  mul_pos (pow_pos (sub_pos.mpr (hu.trans hp)) 2) (pow_pos (sub_pos.mpr hp) 2)

/-- Both poles can coincide or occur in either order. -/
theorem grouped (r s : ℝ) (ha : a < u) (hb : b < v) (hu : u < v)
    (hk : v < k) (hh : k < h) (hp : k ≤ p) (hq : h ≤ q) (hc : 0 < c) :
    ∃ S : Atom u k h, Cut u v r s k (fun t ↦ c * (M a b t / ((p - t) * (q - t))))
      S.f S.m (S.next v) := by
  have hvp := hk.trans_le hp
  have hvq := (hk.trans hh).trans_le hq
  have h₁ := Wp hu hvp
  have h₂ := Wp hu hvq
  let z := M a b q / W u v q
  let m := rem a b u v q z p / W u v p
  have hz : M a b q = z * W u v q := (div_mul_cancel₀ _ h₂.ne').symm
  have hm : rem a b u v q z p = m * W u v p := (div_mul_cancel₀ _ h₁.ne').symm
  have h₃ : 0 < z := div_pos (mul_pos (sub_pos.mpr (ha.trans (hu.trans hvq)))
    (sub_pos.mpr (hb.trans hvq))) h₂
  have h₄ : z < (p - u) * m := by
    apply lt_of_mul_lt_mul_right _ h₁.le
    rw [mul_assoc,← hm]
    exact strict ha hb hu hvp hvq hz
  have h₅ := pos_of_mul_pos_right (h₃.trans h₄) (sub_pos.mpr (hu.trans hvp)).le
  let S : Atom u k h := ⟨p,q,c * m,c * z,hp,hq,mul_pos hc h₅,mul_pos hc h₃,
    by linarith only [mul_lt_mul_of_pos_left h₄ hc]⟩
  obtain ⟨C,D,H⟩ := rem_poly a b u v q z
  rw [H] at hm
  obtain ⟨E,F,J⟩ := double _ _ _ _ _ _ _ _ hm
  refine ⟨S,c * E,c * F,fun t ht _ _ ↦ ?_⟩
  have hp' := sub_pos.mpr (ht.trans_le hp)
  have hq' := sub_pos.mpr ((ht.trans hh).trans_le hq)
  dsimp only
  rw [simple _ _ _ _ _ _ hz t,H,J]
  simp only [f,next,S]
  have hj : poly (c * m) (c * m * (p - 2 * u - 2 * v) - c * z) (c * E) (c * F) t =
      c * poly m (m * (p - 2 * u - 2 * v) - z) E F t := by unfold poly; ring
  rw [hj]
  field_simp
  ring

end Atom

end
end SPR.N9.PolePair

