import SPR.N9.PolePair.Atom

/-!
# Four paired poles from the convex resolution of two interlaced triples
-/

namespace SPR.N9.PolePair

noncomputable section


variable {u v k h j l z N n e a b c : ℝ}

def left (j l z : ℝ) := (l - j) / (z - j)
def right (j l z : ℝ) := (z - l) / (z - j)

theorem split {t : ℝ} (hj : t < j) (hl : j < l) (hz : l < z) :
    (l - t) / (j - t) / (z - t) = left j l z / (j - t) + right j l z / (z - t) := by
  have h₁ := sub_pos.mpr hj
  have h₂ := sub_pos.mpr (hl.trans hz)
  have h₃ := sub_pos.mpr (hj.trans (hl.trans hz))
  rw [left,right]
  field_simp
  ring

theorem four (r s : ℝ) (ha : a < u) (hb : b < v) (hu : u < v)
    (hk : v < k) (hh : k < h) (hj : h < j) (hl : j < l) (hz : l < z)
    (hN : h < N) (hn : N < n) (he : n < e) (hc : 0 < c) :
    ∃ S : Fin 4 → Atom u k h, Cut u v r s k
      (fun t ↦ c * M a b t * ((l - t) / (j - t) / (z - t) * ((n - t) / (N - t) / (e - t))))
      (fun t ↦ ∑ i, (S i).f t) (∑ i, (S i).m) (∑ i, (S i).next v) := by
  have h₁ : 0 < left j l z := div_pos (sub_pos.mpr hl) (sub_pos.mpr (hl.trans hz))
  have h₂ : 0 < right j l z := div_pos (sub_pos.mpr hz) (sub_pos.mpr (hl.trans hz))
  have h₃ : 0 < left N n e := div_pos (sub_pos.mpr hn) (sub_pos.mpr (hn.trans he))
  have h₄ : 0 < right N n e := div_pos (sub_pos.mpr he) (sub_pos.mpr (hn.trans he))
  have pj := (hh.trans hj).le
  have pz := (hh.trans (hj.trans (hl.trans hz))).le
  have pn := hN.le
  have pe := (hN.trans (hn.trans he)).le
  obtain ⟨A,hA⟩ := Atom.grouped r s ha hb hu hk hh pj pn (mul_pos (mul_pos hc h₁) h₃)
  obtain ⟨B,hB⟩ := Atom.grouped r s ha hb hu hk hh pj pe (mul_pos (mul_pos hc h₁) h₄)
  obtain ⟨C,hC⟩ := Atom.grouped r s ha hb hu hk hh pz pn (mul_pos (mul_pos hc h₂) h₃)
  obtain ⟨D,hD⟩ := Atom.grouped r s ha hb hu hk hh pz pe (mul_pos (mul_pos hc h₂) h₄)
  refine ⟨![A,B,C,D],(((hA.plus hB).plus hC).plus hD).change ?_ ?_ ?_ ?_⟩
  · intro t ht _ _
    dsimp only
    rw [split ((ht.trans hh).trans hj) hl hz,split ((ht.trans hh).trans hN) hn he]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · intro t _ _ _
    rw [Fin.sum_univ_four]
    rfl
  · rw [Fin.sum_univ_four]
    rfl
  rw [Fin.sum_univ_four]
  rfl

end
end SPR.N9.PolePair

