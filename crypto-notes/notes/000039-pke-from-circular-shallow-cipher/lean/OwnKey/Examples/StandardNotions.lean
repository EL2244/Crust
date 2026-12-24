import OwnKey.Background.Blocks
import OwnKey.Background.Lengths
import OwnKey.Background.Tables
import OwnKey.Statements.Assumptions
import Shared.Complexity.Boolean.Depth
import Shared.Cryptography.Pseudorandom.Basic
import Shared.Probability.Part

/-! # Our definitions, compared with the shared library's

Our depth is the usual depth of circuits. Our pseudorandomness, in which a circuit reads a table, follows from the usual
one, in which it makes adaptive queries. -/

namespace OwnKey
open Complexity Cryptography Filter Function
open F2 (ofBool toBool)

variable {n d Z : ℕ}

/-- `HasDepth` is the shared library's depth over the full binary basis, with bits in place of truth values. -/
theorem hasDepth_iff_inDepth {f : Str n → F2} :
    HasDepth f d ↔ InDepth (fun x : Fin n → Bool => toBool (f fun j => ofBool (x j))) d := by
  constructor
  · intro formula
    induction formula with
    | input j => exact (InDepth.input j).congr fun _ => F2.toBool_ofBool _
    | const b => exact .const _
    | gate op _ _ left right =>
      exact (InDepth.op (fun a b => toBool (op (ofBool a) (ofBool b))) left right).congr fun _ => by simp
  · rintro ⟨_, circuit⟩
    simpa using circuit.binary_induction (P := fun d g => HasDepth (fun x => ofBool (g fun j => toBool (x j))) d)
      (fun d j => by simpa using HasDepth.input j (d := d)) (fun _ _ => .const _) fun _ op _ _ left right => by
        simpa using HasDepth.gate (fun a b => ofBool (op (toBool a) (toBool b))) left right

/-- A circuit that reads a table can ask an oracle for the few bits that it needs. -/
theorem hasOracleCirc_of_reading_table {D : (Str n → Str n) → F2} (size : HasCirc D Z) :
    HasOracleCirc (fun O (_ : Unit) => D O) (3 * Z + 1) := by
  classical
  obtain ⟨A, few, reads⟩ := exists_bits_read size
  have ask : HasOracleCirc (fun (O : Str n → Str n) (_ : Unit) (i : A) => bit i.1 O) (Fintype.card A * 1) :=
    .pi fun i => (HasOracleCirc.queryBit (Q := Str n) (R := Str n) i.1.2).comp_proj (IsProj.const i.1.1)
  let fill (y : A → F2) (x : Str n) (j : Fin n) : F2 := if read : ⟨x, j, ()⟩ ∈ A then y ⟨_, read⟩ else 0
  have free : IsProj fill := .pi fun x => .pi fun j => by split_ifs <;> fun_prop
  have same (O : Str n → Str n) : D (fill fun i => bit i.1 O) = D O := reads _ _ fun ⟨_, _, ()⟩ read => dite_eq_left read
  refine (((size.comp_proj free).hasOracleCirc.comp ask).congr fun O _ => (same O).symm).mono ?_
  rw [Fintype.card_coe]
  omega

/-- If the mixed cipher is a pseudorandom permutation in the usual sense, then it is pseudorandom in ours. -/
theorem mixedCipherIsPseudorandom_of_prp {P : Equiv.Perm (Str n)}
    (secure : PRP (fun key => Equiv.ofBijective _ (mixedCipher_bijective P key)) (3 * Z + 1) (1 / 3)) :
    MixedCipherIsPseudorandom P Z :=
  fun D size => secure D (hasOracleCirc_of_reading_table size)

/-- It also follows from security against circuits with gates for the cipher and for P. -/
theorem MixedCipherIsSecureWithGates.pseudorandom {P : Equiv.Perm (Str n)} {S : ℕ}
    (secure : MixedCipherIsSecureWithGates P S (1 / 3)) (le : 3 * Z + 1 ≤ S * n) : MixedCipherIsPseudorandom P Z := by
  intro D size
  have encrypt : IsProj fun p : Unit × Str n => (true, true, p.2) := by fun_prop
  have reads := (hasOracleCirc_of_reading_table size).subst_local
    (sim := fun (O : Bool × Bool × Str n → Str n) (_ : Unit) x => O (true, true, x))
    (fun j => (HasOracleCirc.queryBit j).comp_proj encrypt) one_pos
  exact secure (fun O => D fun x => O (true, true, x)) ((reads.comp_proj (.const ((), ()))).mono (by omega))

/-- Against such circuits the key is hard to find as well, since a candidate can be tested on one further plaintext. -/
theorem MixedCipherIsSecureWithGates.key_is_hard_to_find {P : Equiv.Perm (Str n)} {S T q : ℕ} {ε : ℝ}
    (secure : MixedCipherIsSecureWithGates P S ε)
    {A : (Bool × Str n → Str n) → (Fin q → Str n × Str n) → Str n × Str n} (size : HasOracleCirc A T)
    (fits : T + (q + 10) * n ≤ S * n) :
    ((unif _).ex fun key => (examples q (mixedCipher P key)).pr fun pairs => A (bothWays P) pairs = key) ≤
      ε + (2 * (q + 1) ^ 2 + 1) / 2 ^ n := by
  let Oracle := Bool × Bool × Str n → Str n
  have ask {X : Type} [Bits X] {f : Oracle → X → Str n} {s : ℕ} (cipher : Bool) (h : HasOracleCirc f s) :
      HasOracleCirc (fun O x => O (cipher, true, f O x)) (n + s) :=
    ((HasOracleCirc.query.comp_proj (f := fun y : Str n => (cipher, true, y)) (by fun_prop)).comp h).mono (by simp)
  have fixed (x : Fin (q + 1) → Str n) (distinct : Injective x) :
      ((unif _).pr fun key => A (bothWays P) (fun i => (x i.succ, mixedCipher P key (x i.succ))) = key) ≤
        ε + ((q + 1) ^ 2 + 1) / 2 ^ n := by
    let guess (O : Oracle) := A (fun r => O (false, r)) fun i => (x i.succ, O (true, true, x i.succ))
    let Passes (O : Oracle) : Prop := O (true, true, x 0) = O (false, true, x 0 + (guess O).1) ⊞ₙ (guess O).2
    have plaintext (X : Type) [Bits X] (i) : HasOracleCirc (fun (_ : Oracle) (_ : X) => x i) 0 :=
      (IsProj.const (x i)).wiring.hasOracleCirc
    have pairs := HasOracleCirc.pi fun i : Fin q => (plaintext Unit i.succ).prodMk (ask true (plaintext Unit i.succ))
    have with_P := (size.subst_local (sim := fun (O : Oracle) (_ : Unit) r => O (false, r))
      (fun j => (HasOracleCirc.queryBit j).comp_proj ((IsProj.const false).prodMk IsProj.id.snd)) one_pos).comp_proj
      ((IsProj.const ()).prodMk .id)
    have key := IsProj.id (α := Str n × Str n)
    have pad := ask false ((IsProj.const (x 0)).wiring.add key.fst.wiring).hasOracleCirc
    have add := (hasCirc_addMod key.fst.wiring key.snd.wiring).hasOracleCirc.comp
      (pad.prodMk key.snd.wiring.hasOracleCirc)
    have compare := (key.fst.wiring.eqTest key.snd.wiring).hasOracleCirc.comp
      ((ask true (plaintext Unit 0)).prodMk (add.comp (with_P.comp pairs)))
    have advantage := (abs_le.1 (secure (fun O => if Passes O then 1 else 0) (compare.mono (by simp; linarith)))).2
    simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, pr_law] at advantage
    let predict (y : Fin (q + 1) → Str n) := mixedCipher P (A (bothWays P) fun i => (x i.succ, y i.succ)) (x 0)
    have uniform : ((unif _).pr fun y => y 0 = predict y) ≤ 1 / 2 ^ n :=
      (isPart_update 0).pr_le fun y => by simp [predict, pr_block_eq]
    have ideal := (close_permutation_values distinct (Fintype.card_fin _).le).pr_le fun y => y 0 = predict y
    have real : ((unif _).pr fun key => A (bothWays P) (fun i => (x i.succ, mixedCipher P key (x i.succ))) = key) ≤
        (unif _).pr fun key => Passes (cipherAndPermutation (mixedCipherOracle P key) (bothWays P)) :=
      Law.pr_mono _ fun key found => congrArg (mixedCipher P · (x 0)) (Eq.symm found)
    change _ - ((law fun (π : Equiv.Perm (Str n)) i => π (x i)).pr fun y => y 0 = predict y) ≤ ε at advantage
    push_cast at ideal
    rw [add_div]
    linarith
  have collide : ((unif (Fin (q + 1) → Str n)).pr fun x => ¬Injective x) ≤ (q + 1) ^ 2 / 2 ^ n := by
    simpa using pr_not_injective (ι := Fin (q + 1)) (α := Str n)
  have nonneg := OracleIndist.nonneg secure
  calc _ = (unif (Fin (q + 1) → Str n)).ex fun x =>
        (unif _).pr fun key => A (bothWays P) (fun i => (x i.succ, mixedCipher P key (x i.succ))) = key := by
        simp only [examples, ← law_comp (law_restrict (Fin.succ_injective q))]
        exact Law.ex_comm _ (unif _) _
    _ ≤ ε + ((q + 1) ^ 2 + 1) / 2 ^ n + (unif _).pr fun x : Fin (q + 1) → Str n => ¬Injective x :=
        Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun x distinct => fixed x (not_not.1 distinct)
    _ ≤ _ := by linear_combination collide

/-- A shallow pseudorandom function in the usual sense meets the first hypothesis of Corollary 9.5. -/
theorem shallowPseudorandomFunctionExists_of_prf (N : BlockLengths) {K : ℕ → Type} [∀ n, Finite (K n)]
    [∀ n, Nonempty (K n)] {F : ∀ n, K n → Str n → F2} {c : ℕ} {s : ℝ} (pos : 0 < s)
    (shallow : ∀ᶠ n in N.large, ∀ k, HasDepth (F n k) (c * n.log2))
    (secure : ∀ᶠ n in N.large, PRF (F n) (subexponential s n) (1 / 3)) : ShallowPseudorandomFunctionExists := by
  have room : ∀ᶠ n : ℕ in atTop, 3 * subexponential (s / 2) n + 1 ≤ subexponential s n := by growth
  refine ⟨N, c, s / 2, half_pos pos, ?_⟩
  filter_upwards [shallow, secure, N.eventually room] with n shallow secure room
  refine ⟨law (F n), fun f member => ?_, indist_of_entries fun A few => ?_⟩
  · obtain ⟨k, rfl⟩ := mem_support_law.1 member
    exact shallow k
  · exact OracleIndist.values secure Subtype.val (by simp; omega)

end OwnKey
