import SPR.N9.FifthBox.Reject

/-!
# Each cut preserves a putative witness and each leaf excludes one
-/
namespace SPR.N9.FifthBox
noncomputable section

open SPR.N8.Dyadic
namespace Point
variable {p : Point} {b : Cell}

theorem Fits.survive (r : p.Fits b) (w : p.Valid) : b.done = false := by
  have h := not_le.mpr (r.initial_test w)
  rcases w.high with hj|hj
  · have hs : Hi b.s (p.s*p.o/p.o) := by rw [mul_div_cancel_right₀ _ p.op.ne'];exact r.room
    have hl := r.reject w p.op r.o hs (hj.trans_le r.peak)
    simp [Cell.done,h,hl]
  have ht := vzero.symm.trans_lt (vlt.mpr (Tpos b))
  have hr := r.reject w ht (Lo.self _) r.thin ((hj _ ht r.least.le).trans_le r.second)
  simp [Cell.done,h,hr]

theorem Fits.live (r : p.Fits b) (w : p.Valid) (n : Nat) : Cell.scan n b = false := by
  induction n generalizing b with
  | zero => exact r.tighten.survive w
  | succ n ih =>
    simp only [Cell.scan]
    have ht := r.tighten
    rw [ht.survive w]
    rcases ht.split with h|h <;> simp [ih h]


end Point

end
end SPR.N9.FifthBox
