import ConstantDepthEncryption.Background.Schemes
import Shared.Complexity.Definitions.BooleanMeasures

/-!
# Combining schemes by XOR shares (Lemma 9.1)

Bob splits his bit into XOR shares and encrypts one share with each scheme. The result is secure if one of the schemes is. Unlike
the paper, we make one share more and send it in the clear. The encrypted shares are then plain coins, which cost no depth.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Function

variable {ι : Type} [Fintype ι] {PK SK CT : ι → Type} {E : ∀ i, Encryption (PK i) (SK i) Bool (CT i)}

variable (E) in
/-- The combination of the schemes `E i`, with independent keys. -/
def combine : Encryption (∀ i, PK i) (∀ i, SK i) Bool (Bool × ∀ i, CT i) where
  gen := (Law.pi fun i => (E i).gen).map fun keys => (fun i => (keys i).1, fun i => (keys i).2)
  enc pk b := (unif (ι → Bool)).bind fun z => (Law.pi fun i => (E i).enc (pk i) (z i)).map fun c => (b ^^ parityOf z, c)
  dec sk c := some (c.1 ^^ parityOf fun i => (E i).dec (sk i) (c.2 i) = some true)

theorem mem_support_of_mem_combine {keys} (mem : keys ∈ (combine E).gen.support) (i : ι) :
    (keys.1 i, keys.2 i) ∈ (E i).gen.support := by
  obtain ⟨keys, generated, rfl⟩ := Law.mem_support_map.1 mem
  exact Law.mem_support_pi.1 generated i

theorem combine_correct (h : ∀ i, (E i).Correct 0) : (combine E).Correct 0 := correct_zero_iff.2 fun b keys generated _ mem => by
  obtain ⟨z, -, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨c, encrypted, rfl⟩ := Law.mem_support_map.1 mem
  have each i : (E i).dec (keys.2 i) (c i) = some (z i) :=
    correct_zero_iff.1 (h i) (z i) _ (mem_support_of_mem_combine generated i) (c i) (Law.mem_support_pi.1 encrypted i)
  simp [combine, each]

/-- Eve sees the share in the clear, and what she would see of each scheme. -/
theorem view_combine (b : Bool) : ((combine E).view fun _ => b) = (unif (ι → Bool)).bind fun z =>
    (Law.pi fun i => (E i).view fun _ => z i).map fun views => (fun i => (views i).1, b ^^ parityOf z, fun i => (views i).2) := by
  simp only [Encryption.view, combine, Law.pi_bind, Law.pi_map, Law.map_bind, Law.bind_map, Law.map_map]
  exact Law.bind_comm (Law.pi fun i => (E i).gen) (unif (ι → Bool)) _

theorem parityOf_flip [DecidableEq ι] (z : ι → Bool) (i : ι) : parityOf (update z i (!z i)) = !parityOf z := by
  simp only [parityOf, Finset.card_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl fun j mem => by rw [update_of_ne (Finset.ne_of_mem_erase mem)]]
  cases z i <;> simp [Nat.odd_add_one, -Nat.not_odd_iff_even]

variable [∀ i, Bits (PK i)] [∀ i, Bits (CT i)]

/-- One secure component suffices. We fix all the other shares, keys and ciphertexts, and then the bit flips with share `i`. -/
theorem combine_secure {B : GateSet} {s d : ℕ} {ε : ℝ} (i : ι) (secure : Secure (E i) B s d ε) : Secure (combine E) B s d ε := by
  classical
  have flip : Involutive fun z : ι → Bool => update z i (!z i) := fun z => by simp
  -- In the experiment for the bit 1, we flip the coin that is share `i`. The share in the clear is then the same in both.
  rw [Secure, view_combine, view_combine]
  nth_rw 1 [← law_bijective flip.bijective, law_bind]
  refine .bind _ fun z _ => ?_
  have others (b : Bool) : (Law.pi fun j => (E j).view fun _ => update z i b j) =
      (Law.pi fun j => (E j).view fun _ => z j).bind fun views => ((E i).view fun _ => b).map (update views i) := by
    rw [← Law.pi_update]
    exact congrArg Law.pi (funext (apply_update (fun j b => (E j).view fun _ => b) z i b))
  have unchanged := others (z i)
  rw [update_eq_self] at unchanged
  rw [parityOf_flip, Bool.true_xor, Bool.not_not, Bool.false_xor]
  refine .map_wiring ?_ _
  rw [unchanged, others]
  exact .bind _ fun views _ => (secure.any_bits _ _).map_wiring _

/-- Only decryption gets deeper, by a lookup table for the XOR. -/
theorem combine_shallow [∀ i, Bits (SK i)] {w d₁ d₂ d₃ : ℕ} (h : ∀ i, ShallowScheme w d₁ d₂ d₃ (E i))
    (few : 2 * 2 ^ Fintype.card ι ≤ w) (two : 2 ≤ d₂) : ShallowScheme (w * w) d₁ d₂ (d₃ + 2) (combine E) := by
  classical
  have lt := Nat.lt_two_pow_self (n := Fintype.card ι)
  have xor : ShallowMap w 2 fun z : Bool × (ι → Bool) => z.1 ^^ parityOf z.2 := fun _ =>
    (ShallowMap.wiring (f := fun z => z) (d := 0)).lookup (by simpa using few) (by simp; omega) (injective_id.factorsThrough _)
  have gen : ShallowLaw w d₁ (combine E).gen := ShallowLaw.image (ShallowRandom.pi fun i => (h i).gen) (.wiring (d := 0))
  have enc : ShallowRandom w (0 + d₂) (uncurry (combine E).enc) := .bind .unif
    (.prod (.pure (xor.comp_wiring fun z : (_ × Bool) × _ => (z.1.2, z.2)).deeper)
      (.pi fun i => (h i).enc.comp_wiring fun z : ((∀ i, PK i) × _) × (ι → Bool) => (z.1.1 i, z.2 i)))
  have share i : ShallowMap w d₃ fun z : SK i × CT i => decide ((E i).dec z.1 z.2 = some true) :=
    (((h i).dec (.inr ())).congr fun z => by rw [uncurry]; rcases (E i).dec z.1 z.2 with _ | _ | _ <;> decide).decide
  have dec : ShallowMap w (d₃ + 2) (uncurry (combine E).dec) :=
    (xor.comp (.prodMk (.wiring (f := fun z : (∀ i, SK i) × Bool × ∀ i, CT i => z.2.1))
      (.pi fun i => (share i).comp_wiring fun z : (∀ i, SK i) × Bool × ∀ i, CT i => (z.1 i, z.2.2 i)))).some
  have total {A : ι → Type} [∀ i, Bits (A i)] (short : ∀ i, len (A i) ≤ w) : len (∀ i, A i) < w * w :=
    calc _ ≤ Fintype.card ι * w := len_pi.trans_le ((Finset.sum_le_sum fun i _ => short i).trans (by simp))
      _ < w * w := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact ⟨ShallowRandom.mono gen w.le_mul_self le_rfl, enc.mono w.le_mul_self (by omega), dec.mono w.le_mul_self le_rfl,
    (total fun i => (h i).short.1).le, (total fun i => (h i).short.2.1).le,
    by rw [len_prod, len_bool, add_comm]; exact total fun i => (h i).short.2.2⟩

/-- The secret keys can be attacked side by side. -/
theorem combine_broken [∀ i, Bits (SK i)] {s d : ℕ} (h : ∀ i, KeyRecovered (E i) s d) :
    KeyRecovered (combine E) (Nat.card ι * s) d := keyRecovered_iff.2 <| .pi fun i =>
  (keyRecovered_iff.1 (h i)).comp_wiring (fun keys : KeyPair (combine E) => ⟨_, _, mem_support_of_mem_combine keys.generated i⟩)
    fun j => .inl ⟨⟨i, j⟩, rfl⟩

end ConstantDepthEncryption
