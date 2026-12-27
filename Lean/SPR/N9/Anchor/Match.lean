import SPR.N9.Anchor.Compare

/-!
# Retain the second weak odd root in the price at a
-/

namespace SPR.N9.Anchor

noncomputable section

/-- Keep the positivity used at cancellation alongside the comparison. -/
structure Match (x y : ℝ) : Prop where
  pos : 0 < x
  le : x ≤ y

theorem Match.mul {a b c d : ℝ} (h : Match a b) (k : Match c d) :
    Match (a * c) (b * d) :=
  ⟨mul_pos h.pos k.pos,mul_le_mul h.le k.le k.pos.le (h.pos.le.trans h.le)⟩

namespace Frame

variable (L : Frame)

theorem nmul {e f : ℝ} (h : L.a < e) (hf : e < f) : Match (L.n e) (L.n f) :=
  ⟨L.np h,L.nm h hf⟩

private theorem cancelled : -L.n L.r * (1 + L.price) * L.x = L.price - L.x := by
  have ht := sub_pos.mpr L.τr
  have hb := sub_pos.mpr L.ab
  have hr := sub_pos.mpr L.rb
  unfold x price n
  field_simp
  ring

theorem second : L.x * L.J * (1 + L.price * L.m L.u) ≤ L.gain * (L.price - L.x) := by
  have h₁ := L.nmul L.aρ L.ρη
  have h₂ : Match ((1 + L.price * L.m L.u) * L.n L.π) (L.n L.d) :=
    ⟨mul_pos (add_pos zero_lt_one (mul_pos L.price_pos (L.mp L.bu)))
      (L.np (L.aρ.trans (L.ρη.trans (L.ηξ.trans L.ξπ)))),L.n_le⟩
  have h₃ := L.nmul (L.ab.trans L.bγ) L.γL
  have h₄ := L.nmul (L.ab.trans L.bδ) L.δo
  have h₅ := L.nmul (L.ab.trans L.bs) L.sB
  have h₆ := L.nmul (L.ab.trans L.bh) L.hj
  have h₇ := L.nmul (L.ab.trans L.bl) (L.lp.trans (L.pq.trans L.qz))
  have h₈ : Match 1 (L.a / L.τ) := ⟨zero_lt_one,(one_le_div L.τp).mpr L.τa.le⟩
  have h₉ : Match (L.n L.c) (L.n L.c) := ⟨L.np L.ac,le_rfl⟩
  have hw := ((h₈.mul (((h₉.mul h₂).mul h₆).mul h₇)).mul (((h₁.mul h₅).mul h₃).mul h₄)).le
  rw [one_mul,← L.at_a] at hw
  have hv : 0 < L.n L.π := L.np (L.aρ.trans (L.ρη.trans (L.ηξ.trans L.ξπ)))
  have hp := mul_pos (mul_pos (mul_pos (mul_pos h₁.pos hv) h₃.pos) h₄.pos)
    (mul_pos (mul_pos h₅.pos h₆.pos) h₇.pos)
  apply le_of_mul_le_mul_left _ hp
  rw [← L.cancelled,J]
  have ht := mul_le_mul_of_nonneg_right hw
    (mul_pos (add_pos zero_lt_one L.price_pos) L.x_pos).le
  convert ht using 1 <;> ring

end Frame

end
end SPR.N9.Anchor

