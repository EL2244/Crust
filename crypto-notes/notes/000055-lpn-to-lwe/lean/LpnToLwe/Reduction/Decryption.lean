import LpnToLwe.Circuits.Running
import LpnToLwe.Circuits.Programming
import LpnToLwe.LPN.Locks
import Shared.Complexity.Circuit.MajoritySize

/-!
# The checked circuit that decrypts the keys

The reader holds the LPN secret `y` and some work space. For each input wire and each symbol of its key, a program
tests the condition of the wire and decrypts the symbol. The ciphertexts are public bits.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Matrix Finset

variable {R B : Type} [CommRing R] [Fintype B] [DecidableEq B] {k t w b h j : ℕ}

/-- The value of the wire `[f(y) = v]`, followed by the decryption of a symbol. -/
def openSymbol (f : Fin k → Str w) (v : Str w) (z : Str k × (Fin b → Fin t → Str k × F2)) : F2 × Str b :=
  (if linearMap f z.1 = v then 1 else 0, fun i => majorityDecrypt z.1 (z.2 i))

theorem openSymbol_hasCirc (vote : HasCirc (majority (ι := Fin t)) (2 * k * (2 * k + 2) ^ 2)) (hk : 100 ≤ k)
    (ht : t ≤ 2 * k) (hw : w ≤ k) (hb : b ≤ k) (f : Fin k → Str w) (v : Str w) :
    HasCirc (openSymbol (b := b) (t := t) f v) (k ^ 5 - 2) := by
  let Z := Str k × (Fin b → Fin t → Str k × F2)
  have secret (r) : IsProj fun z : Z => z.1 r := by unfold Z; fun_prop
  have map := HasCirc.sum univ fun r _ =>
    HasCirc.smul (s := 0) (t := 0) (g := fun _ => f r) (secret r).hasCirc (IsProj.hasCirc (by fun_prop))
  replace map := map.congr (g := fun z => linearMap f z.1) fun z =>
    sum_congr rfl fun r _ => by rw [← Nat.cast_smul_eq_nsmul F2, ZMod.natCast_zmod_val]
  have sample (i s) :=
    HasCirc.add (s := 0) (f := fun z : Z => (z.2 i s).2) (IsProj.hasCirc (by unfold Z; fun_prop)) <|
      HasCirc.sum univ fun r _ => IsProj.op (· * ·) (f := fun z : Z => (z.2 i s).1 r) (by unfold Z; fun_prop) (secret r)
  refine (((hasCirc_eq_const v).comp map).prodMk (HasCirc.pi_const fun i =>
    vote.comp (f := fun (z : Z) s => (z.2 i s).2 + (z.2 i s).1 ⬝ᵥ z.1) (HasCirc.pi_const (sample i)))).mono ?_
  simp only [len_fun, len_F2, card_univ, Fintype.card_fin, mul_one, zero_add]
  have grow (i : ℕ) : 100 * k ^ i ≤ k ^ (i + 1) := by rw [pow_succ']; gcongr
  have := And.intro (grow 1) <| And.intro (grow 2) <| And.intro (grow 3) (grow 4)
  norm_num only [pow_one] at this
  calc _ ≤ k + k * (k + k) + k * (2 * k * (2 * k + 2) ^ 2 + 2 * k * (k * (1 + 1) + 1)) := by gcongr
    _ ≤ _ := Nat.le_sub_of_add_le (by ring_nf; omega)

/-- The circuit of Proposition 10.2. Its input wires are those of the reader, evaluated at `y` followed by zeros. -/
theorem exists_decryption (ρ : LinearReader R B (Str w)) (fits : ρ.toReader.Fits h j) (hk : 100 ≤ k) (hw : w ≤ k)
    (hb : b ≤ k) (room : k ^ 6 ≤ Fintype.card B) (d : ℕ) :
    ∃ t, k ≤ t ∧ t ≤ 2 * k ∧ ∃ (f : ρ.Map → Fin k → Str w)
      (gs : List (Gate (Str k × (ρ.Map × Str w → Fin d × Fin b → Fin t → Str k × F2)))),
      let V := forms R (Set.range fun (ν : ρ.Map × Str w) z => linearMap (f ν.1) z.1 = ν.2)
      IsCircuit (Set.range fun i z => bit i z.2) V gs ∧
      (∃ n ≤ ρ.toReader.size * d * (4 * k ^ 5), ρ.toReader.Rounds h j (8 * 2 ^ b) n gs) ∧
      ∀ (ν : ρ.Map × Str w) (l : Fin d) (v : Str b),
        (fun z => 𝟙[linearMap (f ν.1) z.1 = ν.2 ∧ (fun i => majorityDecrypt z.1 (z.2 ν (l, i))) = v]) ∈
          extend V gs := by
  obtain ⟨t, lower, upper, vote⟩ := exists_hasCirc_majority (x := k) (by omega)
  have small : 3 * k ≤ k ^ 5 := by rw [pow_succ]; gcongr; exact le_trans (by omega) (Nat.le_self_pow (by simp) k)
  have large : 2 * k ^ 5 ≤ k ^ 6 := by rw [pow_succ' k 5]; gcongr; omega
  obtain ⟨place⟩ : Nonempty (Fin k ↪ B) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  let Y := Str k × (ρ.Map × Str w → Fin d × Fin b → Fin t → Str k × F2)
  let f (i : ρ.Map) (r : Fin k) := ρ.map i (place r)
  let memory (z : Y) : B → F2 := Function.extend place z.1 0
  have restrict (i z) : linearMap (ρ.map i) (memory z) = linearMap (f i) z.1 :=
    (Fintype.sum_of_injective place place.injective _ _ (fun r hr => by simp [memory, Function.extend_apply' _ _ r hr])
      fun r => by simp only [memory, place.injective.extend_apply, f]).symm
  let select (o : (ρ.Map × Str w) × Fin d) (z : Y) := (z.1, fun i => z.2 o.1 (o.2, i))
  obtain ⟨gs, circuit, rounds, known⟩ := Reader.run (pub := Set.range fun i (z : Y) => bit i z.2) (σ := memory)
    (V := forms R (Set.range fun (ν : ρ.Map × Str w) z => linearMap (f ν.1) z.1 = ν.2)) (τ := k ^ 5) fits
    (fun ν => mem_forms ⟨ν, by simp only [restrict, true_and]⟩) (univ.map place)ᶜ
    (ξ := fun o z => bits (openSymbol (f o.1.1) o.1.2 (select o z))) fun o => by
      refine ((Computes.ofCircuit (openSymbol_hasCirc vote hk upper hw hb (f o.1.1) o.1.2)).comp (select o)).mono ?_
        (by simp only [card_compl, card_map, card_univ, Fintype.card_fin]; omega) (by omega)
        (Set.range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, rfl⟩)
      rintro _ ⟨_, ⟨⟨r, _⟩ | ⟨i, c⟩, rfl⟩, rfl⟩
      · exact .inr ⟨place r, by simp, funext fun z => place.injective.extend_apply _ _ r⟩
      · exact .inl ⟨⟨o.1, (o.2, i), c⟩, rfl⟩
  have results : Fintype.card (Idx (F2 × Str b)) = 1 + b := by simp [card_idx]
  rw [results, pow_add, ← mul_assoc] at rounds
  refine ⟨t, lower, upper, f, gs, circuit, ⟨_, ?_, rounds⟩, fun ν l v => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right d (Nat.le_add_right _ _)) (by omega)
  · simpa [Faithful.inj.eq_iff, openSymbol, select] using known (ν, l) (bits ((1 : F2), v))

end LpnToLwe
