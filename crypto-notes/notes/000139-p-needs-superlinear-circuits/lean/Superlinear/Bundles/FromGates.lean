import Superlinear.Networks.Basic
import Superlinear.Halving.Powers

/-! # From gates to bundles (Lemma 10.8)

Laying `l` sites on top of one another turns an array count into a bundled sum, with the count itself as the circuit.
The only work is with the data, because the circuit of a bundled sum may read them only through its tables. The data
are short, so they can be brought in wastefully, with a bundle of its own for every bit. Then each table reads only one
bit of the data. `Bundles/ToNetwork.lean` goes on from the bundled sum to the network of the lemma. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {G H K Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H] [DecidableEq H]
  [AddCommGroup K] [Fintype K] [DecidableEq K] [Bits Δ]

/-- The data can be put together, without gates, from one *column* of at most `ρ` bits at each site. -/
def HasColumns (A : Translations G Δ) (ρ : ℕ) : Prop :=
  ∃ (γ : Type) (_ : Strings γ) (_ : Fintype γ) (column : Δ → γ) (assemble : (G → γ) → Δ),
    len γ ≤ ρ ∧ HasCirc column 0 ∧ HasCirc assemble 0 ∧ ∀ δ, (assemble fun a => column (A.act a δ)) = δ

/-- The data of an invariant sum with the sites `K` are its input, an array of words of `d` bits, and its scale of `w`
bits. The column of a site consists of the whole scale and an equal share of the input. -/
theorem hasColumns_input {β : K →+ G} (injective : Function.Injective β) {d w ρ : ℕ}
    (short : Fintype.card G * d ≤ ρ * Fintype.card K) :
    HasColumns (((arrays G (Word d)).restrict β).prod (common K (Word w))) (ρ + w) := by
  obtain ⟨I, _, _, site, cosets⟩ := exists_cosets injective
  rw [← Fintype.card_congr site, Fintype.card_prod, Nat.mul_right_comm] at short
  refine ⟨(I → Word d) × Word w, inferInstance, inferInstance, fun p => (fun i => p.1 (site (i, 0)), p.2),
    fun D => (fun g => (D (site.symm g).2).1 (site.symm g).1, (D 0).2), ?_, by gates, by gates,
    fun p => by simp [← cosets]⟩
  lengths
  exact Nat.add_le_add_right (Nat.le_of_mul_le_mul_right short Fintype.card_pos) _

/-- An array count is a bundled sum, if the sites `H` are laid on top of one another and the sites `K` remain. -/
theorem IsArrayCount.bundle {A : Translations G Δ} {F : Δ → ℝ} {s ρ : ℕ} (h : IsArrayCount A F s)
    (columns : HasColumns A ρ) (φ : H × K ≃+ G) :
    IsBundledSum (A.restrict (remaining φ)) (Fintype.card H) (s + 4 + ρ * (Fintype.card H + 3)) 1 F := by
  obtain ⟨γ, _, _, column, assemble, short, columnWiring, wiring, inverse⟩ := columns
  obtain ⟨Φ, count, value⟩ := h.of_columns φ wiring inverse
  have : DecidableEq (Idx γ) := Classical.decEq _
  -- The table of the bundle `(j, f₀)` forces it to hold bit `j` of the column of the site `f₀` at the position `f₀`,
  -- and zeros elsewhere.
  let content (j : Idx γ × H) (δ : Δ) (f : H) : F2 := if f = j.2 then bit j.1 (column (A.act (φ (j.2, 0)) δ)) else 0
  have reads (j : Idx γ × H) : Reads 1 fun δ y => 𝟙[y = content j δ] := by
    have oneBit :=
      (Reads.all fun b : F2 => b).comp (φ := fun δ => bit j.1 (column (A.act (φ (j.2, 0)) δ))) (by gates)
    exact (oneBit.mono (by simp)).determines fun δ δ' same => by simp only [content, same]
  have forced (δ : Δ) (Y : H × K → Idx γ × H → F2) :
      (∀ a j, (fun f => Y (f, a) j) = content j (A.act (φ (0, a)) δ)) ↔
        Y = fun p j => content j (A.act (φ (0, p.2)) δ) p.1 :=
    ⟨fun h => funext fun p => funext fun j => congrFun (h p.2 j) p.1, fun h a j => by rw [h]⟩
  -- So the circuit at each position finds its column by adding up these bundles.
  have collect : HasCirc (fun Y : H × K → Idx γ × H → F2 => ofBits γ fun j => ∑ f₀, Y 0 (j, f₀))
      (len γ * Fintype.card H) := by
    gates
    rw [card_idx]
  have circuit :=
    (count.comp (B := (arrays (H × K) (Idx γ × H → F2)).withArray γ) (Circ.snd Circ.id) fun _ _ => rfl).subst collect
  have := Nat.mul_le_mul_right (Fintype.card H) short
  refine ⟨H, Idx γ × H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    fun j δ y => 𝟙[y = content j δ], rfl, by rw [Fintype.card_prod, card_idx, Nat.mul_add]; omega,
    circuit.mono (by rw [Nat.mul_add]; omega), reads, fun _ _ _ => .ind _, fun δ => ?_⟩
  simp only [restrict_act, remaining_apply, prod_ind, forced, mul_comm _ (ind _), sum_ind_eq]
  rw [value]
  refine congrArg Φ (funext fun p => ext_bits fun j => ?_)
  simp [content, ← map_add]

/-- **Lemma 10.8, first half.** If the columns are short, a count of size `2 ^ n` is a bundled sum of size `2 ^ (n + 1)`
with bundles of `2 ^ h` bits. So we start with twice as many bits as the count had gates. -/
theorem IsArrayCount.bundle_of_short_columns {k h n y ρ : ℕ} {A : Translations (Word (k + h)) Δ} {F : Δ → ℝ}
    (count : IsArrayCount A F (2 ^ n)) (columns : HasColumns A ρ) (size : ρ ≤ 2 ^ y) (short : y + h + 5 ≤ n) :
    IsBundledSum (A.restrict (remaining (joinSites k h))) (2 ^ h) (2 ^ (n + 1)) 1 F := by
  have bundled := count.bundle columns (joinSites k h)
  rw [card_word] at bundled
  have forData : ρ * (2 ^ h + 3) ≤ 2 ^ y * 2 ^ (h + 2) :=
    Nat.mul_le_mul size (by have := Nat.two_pow_pos h; rw [pow_add]; omega)
  have room : 2 ^ 3 * (2 ^ y * 2 ^ (h + 2)) ≤ 2 ^ n := by compare_exponents
  have : 0 < 2 ^ y * 2 ^ (h + 2) := by positivity
  exact bundled.mono (by rw [pow_succ 2 n]; omega) le_rfl

end Superlinear
