import SPR.N9.LongPair.Order
import SPR.N9.Coupled.Three

/-!
# Two lower orders with unchanged roots and the shared four-cut order
-/
namespace SPR.N9.LongPair.Chart
noncomputable section

open Polynomial Bands Ratio Shift
variable (C : Chart)

open Coupled Normal Across45

theorem start_bounds : C.ρ ≤ C.start ∧ C.start < C.ξ := by
  unfold start
  cases C.opening with
  | moved _ b =>
    exact ⟨(C.ρc.trans (b.left 2 (by decide) (by decide))).le,
      b.before true true 0 (by decide) (by decide)⟩
  | _ => exact ⟨le_rfl,C.ρη.trans C.ηξ⟩

theorem ξv : C.ξ < C.v := C.ξπ.trans (C.πu.trans (C.us.trans C.sv))
theorem vf : C.v < C.f := C.vi.trans (C.iK.trans C.Kf)
theorem fq₀ : C.f < C.q := C.fd.trans (C.dg.trans (C.gB.trans (C.BY.trans (C.Yγ.trans
  (C.γL.trans (C.Lw.trans (C.wj.trans (C.jp.trans (C.pN.trans (C.Nδ.trans C.δq))))))))))

theorem move_exists : Nonempty (Move C.ρ C.start C.v C.f C.q C.W) := by
  unfold start
  cases C.opening with
  | moved _ b =>
    let L : Layout := ⟨_,raw_valid C.R C.hz C.ht, rawPin C.ht b,rawPin C.ht C.three,
      rawPin C.ht C.four,rawPin C.ht C.fourH,rawPin C.ht C.five,rawPin C.ht C.six,
      rawPin C.ht C.seven,rawPin C.ht C.sevenH⟩
    exact choose_move (L.ρc.trans L.ca) L.au L.uv L.vp C.qW (reserve L)
  | _ => exact ⟨⟨C.W,1,C.qW,le_rfl,le_rfl,one_mul _,one_mul _⟩⟩

def move := C.move_exists.some
abbrev farPole := C.move.w

end
end SPR.N9.LongPair.Chart
