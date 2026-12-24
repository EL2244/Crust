import Mod2Mod3.Scheme.Lookups
import Mod2Mod3.Scheme.Pads.Decomposition
import ThreeXors.GeneralTheorem.ExplicitTree.PadsGivePublicKeys

/-! # Pads from a lookup matrix, at an explicit scale

Three XORs turns a lookup matrix into pads if the setting leaves room for the two-part decomposition. We check that it does
when the number K of lookups is polynomial in ω and the scale is at least (K U)^10. The paper's bound is U^(9x) for
K ≤ (8U)^x, which is about the same. -/

namespace Mod2Mod3
open Pke Filter Finset Function Pke.GeneralProof Pke.WeakPrfs.Lin Mod2Mod3.Pads

/-- In the definition of Three XORs, the K factors of a product share one table. So a pointer also says which factor it
belongs to. -/
private theorem LookupMatrix.toThreeXors {N K b L : ℕ} (h : LookupMatrix N K b L) : Generic.LookupMatrix N K b b L := by
  obtain ⟨Ω, Term, Pointer, _, _, _, _, table, pointer, terms, entries, random⟩ := h
  have := Fintype.ofFinite Ω
  obtain ⟨r, card⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := Ω)).ne'
  have coins := (Fintype.equivFinOfCardEq card).symm
  have term := (Fintype.equivFin Term).symm
  obtain ⟨code, faithful⟩ := exists_code (Fin K × Pointer) (k := b) (by simpa using entries)
  let shared (ω : Ω) (row : V N × V N) (i : Term) : V b → F2 := extend code (fun t => table ω row (i, t)) 0
  refine ⟨r, Fintype.card Term, fun k i column a => code (a, pointer (coins k) column (term i) a), fun _ _ _ _ => 0,
    fun k i upper lower => shared (coins k) (upper, lower) (term i), fun _ (y : V K) => (∏ a, y a : F2), terms,
    (pseudorandom_iff (ι := V N × V N × V N) _ _ _).2 ?_⟩
  have flat := (random.uncurry.restrict (Equiv.prodAssoc (V N) (V N) (V N)).symm.injective).comp_key
    (law_bijective coins.bijective)
  have entry (ω row column) : lookups (table ω row) (pointer ω column) =
      ThreeXors.sum _ fun i => (∏ a, shared ω row (term i) (code (a, pointer ω column (term i) a)) : F2) := by
    refine Eq.trans ?_ (ThreeXors.Split.sum_eq _ _).symm
    simp only [shared, faithful.extend_apply]
    exact (term.sum_comp _).symm
  simp only [entry] at flat
  exact flat.mono le_rfl (by rw [inv_cast]; simp [lv])

private theorem exponent_pos (κ : ℕ) : ∀ r, 0 < Generic.exponent κ r
  | 0 => Nat.succ_pos _
  | _ + 1 => Nat.succ_pos _

/-- **Fact 11.5.** Here ω = 2^j, and κ is a constant of the general construction, which determines U as a power of ω. -/
theorem pads_of_lookupMatrix {κ : ℕ} (κ_pos : 0 < κ) (q : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ {z K L : ℕ},
    K < (2 ^ j) ^ q → ((K + 1) * Generic.U κ j) ^ 10 ≤ z → LookupMatrix (Generic.U κ j * z) K z (L + Generic.U κ j * z) →
    PadsI κ (2 ^ j) z (Generic.U κ j * z) (2 ^ L) (lv L) := by
  have E_pos : 0 < Generic.E κ := exponent_pos κ _
  obtain ⟨b₀, decomposition⟩ := eventually_atTop.1 (two_part_decomposition (q + Generic.E κ))
  filter_upwards [eventually_ge_atTop (b₀ + 2),
    show ∀ᶠ j : ℕ in atTop, Generic.segments κ * (Generic.segments κ + Generic.E κ * j + 2) ≤ 2 ^ j by growth]
    with j large tree z K L few scale matrix
  have ω_le : 2 ^ j ≤ Generic.U κ j := Nat.le_self_pow E_pos.ne' _
  have four_le : 4 ≤ 2 ^ j := two_pow_le (i := 2) (by omega)
  -- The logarithm of K U lies between j and a fixed multiple of j, so the decomposition costs less than ω.
  have lower : 2 ^ j ≤ (K + 1) * Generic.U κ j := ω_le.trans (Nat.le_mul_of_pos_left _ K.succ_pos)
  have upper : (K + 1) * Generic.U κ j ≤ 2 ^ ((q + Generic.E κ) * j) := by
    rw [pow_mul']
    exact mul_le_pow_add few le_rfl
  have nonzero := ((Nat.two_pow_pos j).trans_le lower).ne'
  have log_ge := (Nat.le_log2 nonzero).2 lower
  have log_le := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.log2_self_le nonzero).trans upper)
  obtain ⟨Block, _, _, τ, s, cheap, s_le, parts⟩ := decomposition _ (le_trans (by omega) log_ge)
  replace cheap := cheap.trans (two_pow_le (Nat.le_of_mul_le_mul_left (s_le.trans log_le) (by omega)))
  have ω_le_z : 2 ^ j ≤ z := lower.trans ((Nat.le_self_pow (by decide) _).trans scale)
  have blocks : 256 * (Fintype.card Block + 1) ^ 3 ≤ 2 ^ j := by
    refine le_trans ?_ ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans cheap)
    refine (mul_le_pow_add (show 256 ≤ 2 ^ 8 by decide) (pow_le_pow_mul Nat.lt_log2_self 3)).trans (two_pow_le ?_)
    have := Nat.le_self_pow (show 3 ≠ 0 by decide) ((Fintype.card Block).log2 + 2)
    omega
  have room := Nat.mul_le_mul_right z four_le
  refine pads_of_lookup fitSt (formsSt fitSt) (L := Block) (τ := τ) (B := z)
    ⟨κ_pos, tree, by omega, le_rfl, Fintype.card_pos, cheap, by omega⟩ (by omega) (fun f long short => ?_)
    (matrix.mono le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right z ω_le) L)).toThreeXors
  exact parts Nat.lt_log2_self.le (by rw [pow_mul]; exact (Nat.pow_le_pow_left (Nat.log2_self_le nonzero) 10).trans scale)
    long short

end Mod2Mod3
