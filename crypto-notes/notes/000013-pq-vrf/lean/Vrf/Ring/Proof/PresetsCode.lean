import Vrf.Ring.Proof.Presets
import Vrf.Ring.Proof.Stuck
import Vrf.Ring.Proof.Paths.Listed
import Vrf.Ring.Proof.Degree
import Vrf.Ring.Proof.Calls
/-! # The tree of the code, and the size of the proof -/
noncomputable section
namespace Vrf.Ring
open Classical Fintype Vrf.Vole Finset
theorem Code.size_eq : Order.size (fun _ : Fin 11 => 10) = 22528 := by rw [Order.size_eq]; simp
theorem Code.spot_eq (x : Code.Leaf) : Order.spot x = Code.spotOf x := by
  rw [Order.spot_low (x := x) (J := 2048) (fun _ => le_rfl) (Code.num_lt x.2), Code.size_eq, Code.spotOf, add_assoc]; rfl
theorem Code.heap_eq {p : ℕ} (hp : 0 < p) (h : p < 45056) : Code.heap p = Order.heap (fun _ : Fin 11 => 10) p := by
  fun_induction Code.heap p with
  | case1 p c a b => rw [Order.heap, if_pos (Code.size_eq ▸ c), a (by omega) (by omega), b (by omega) (by omega)]
  | case2 p c =>
    rw [Order.heap, if_neg (Code.size_eq ▸ c)]
    refine congrArg _ (Order.spot_inj ?_)
    rw [Order.spot_onto (by rw [Code.size_eq, mem_Ico]; omega), Code.spot_eq, Code.spotOf_leafAt (by omega) h]
theorem Code.tree_eq : (Code.heap 2, Code.heap 3) = (Order.heap (fun _ : Fin 11 => 10) 2, Order.heap _ 3) := by
  rw [Code.heap_eq two_pos (by omega), Code.heap_eq three_pos (by omega)]
theorem orderPins : OrderPins := Code.tree_eq

theorem Setup.miss_eq (S : Setup) (X M : Type) :
    (S.whole X M).faker.stuck = (1 - valid S.G S.z (Fits S.G S.tree S.cap)) ^ S.z.counters := hashedStuck ..
theorem Setup.nv_eq (S : Setup) (X M : Type) : S.nv X M = 4 * ∑ i, 2 ^ (S.G.n i + 1) + 2 * Nat.card S.G.E + 16 := by
  rw [Nat.card_eq_fintype_card]; rfl
theorem Code.share : Order.ways 24 7 11 0 * 46 ^ 11 ≤ Nat.card {c : Code.G.Chal // c ≠ 0 ∧ Fits Code.G (Code.heap 2, Code.heap 3) 106 c} + 1 := by
  rw [Code.tree_eq]
  have s : Order.size Code.G.n = 22528 := Code.size_eq
  refine Order.share Code.G (fun _ => trivial) (J := 2048) (w := 9) (lo := 64) (fun _ => le_rfl) (s ▸ ?_) (s ▸ ?_) ?_ ?_ ?_ <;>
    decide +kernel
theorem Code.miss : (1 - valid Code.setup.G Code.setup.z (Fits Code.setup.G Code.setup.tree Code.setup.cap)) ^ Code.setup.z.counters ≤ 1 / 2 ^ 1000 :=
  Order.miss_le _ _ _ (s := 7) (w := 9) Code.share Code.card_challenges rfl rfl rfl (by decide +kernel)
theorem codeStall : CodeStall := by
  refine ⟨fun X M => ⟨?_, (Setup.miss_eq ..).trans_le Code.miss⟩, fun q => (stall_le _ Code.small.digest rfl Code.miss q).trans ?_⟩
  · rw [Setup.nv_eq, show Nat.card Code.setup.G.E = 312 from Crt.card_products,
      show ∑ i, 2 ^ (Code.setup.G.n i + 1) = ∑ _i : Fin 11, 2048 from rfl]
    simp
  · rw [show 1000 = 256 + 744 from rfl, pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 (by exact_mod_cast min_le_right ..)) (by positivity)

theorem Preset.bytes_eq (p : Preset) (a b c v : ℕ) : p.bytes a b c v =
    (128 + a + b * (p.τ - 1) + c * 312 + 512 + 128 * (p.d - 1) + 128 * p.cap + 256 * p.τ + 160 + 7) / 8 + v := by
  have e : Fintype.card p.frame.G.E = 312 := Nat.card_eq_fintype_card.symm.trans Crt.card_products
  simp only [Preset.bytes, Preset.layout, e, List.map, List.sum_cons, List.sum_nil]
  omega
theorem proofBytes : ProofBytes := fun X M => by
  have w : Fintype.card (Wire c10) = 1195 := by decide +kernel
  have m : Fintype.card (Code.setup.whole X M).S.Mask = 12 := by simp
  rw [w, m, Preset.bytes_eq]; decide +kernel
end Vrf.Ring
