import Deniable.Primitives

/-!
# Functional encryption with programmable keys (Section 6)

A function key for a randomized function `f` turns an encryption of `w` into a sample of `f w`. The holder of the master key can
also *program* a function key to give a chosen output on one ciphertext. The functions form a family `f (φ, ·)`, where `φ` is a
description of polynomial length, such as a circuit.

The rest of the development uses only the two structures below and the last theorem of this file.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace Deniable
open Complexity Cryptography Filter

variable {W Φ O : ℕ → Type} [∀ n, Coded (W n)] [∀ n, Coded (Φ n)] [∀ n, Coded (O n)]

variable (W) in
/-- The algorithms `Gen` and `Enc`, for plaintexts in `W`. A master key is a seed. -/
structure PublicKeys where
  (pk ciphertext : Length)
  gen : Sampler fun n => Str (pk n) × Seed n
  encrypt : Randomized (fun n => Str (pk n) × W n) fun n => Str (ciphertext n)

/-- The algorithms `KeyGen` and `Prog`, decryption with a function key, and the three properties of Proposition 6.1. -/
structure FunctionKeys (E : PublicKeys W) (f : ∀ {n}, Φ n → W n → Law (O n)) (length : Length) where
  keyGen : Randomized (fun n => Seed n × Φ n) fun n => Str (length n)
  program : Randomized (fun n => Seed n × Φ n × Str (E.ciphertext n) × O n) fun n => Str (length n)
  decrypt : Algorithm (fun n => Str (length n) × Str (E.ciphertext n)) O
  programming : ∀ {n} {msk : Seed n} {φ c o K}, K ∈ (program (msk, φ, c, o)).support → decrypt (K, c) = o
  pseudorandomness : ∀ (φ : ∀ n, Φ n) (w : ∀ n, W n) (o : ∀ n, O n),
    (fun n => do
      let (pk, msk) ← E.gen n
      let c ← E.encrypt (pk, w n)
      let K ← program (msk, φ n, c, o n)
      pure (pk, c, K)) ≋
    fun n => do
      let (pk, msk) ← E.gen n
      let c ← unif (Str (E.ciphertext n))
      let K ← program (msk, φ n, c, o n)
      pure (pk, c, K)
  simulation : ∀ (φ : ∀ n, Φ n) (w : ∀ n, W n),
    (fun n => do
      let (pk, msk) ← E.gen n
      let c ← E.encrypt (pk, w n)
      let K ← keyGen (msk, φ n)
      pure (pk, c, K)) ≋
    fun n => do
      let (pk, msk) ← E.gen n
      let c ← unif (Str (E.ciphertext n))
      let o ← f (φ n) (w n)
      let K ← program (msk, φ n, c, o)
      pure (pk, c, K)

namespace Keys

/-! ## Tables of labels -/

section
variable {d : ℕ} {α : Type}

/-- The labels that the bits of `w` pick from a table. -/
def pick (w : Str d) (Γ : Fin d → F2 → α) : Fin d → α := fun j => Γ j (w j)

/-- The table from which `w` picks `σ` and leaves `σ'`. -/
def table (w : Str d) (σ σ' : Fin d → α) : Fin d → F2 → α := fun j γ => if γ = w j then σ j else σ' j

@[simp] theorem pick_table (w : Str d) (σ σ' : Fin d → α) : pick w (table w σ σ') = σ := funext fun _ => ite_eq_left rfl

theorem law_table [Finite α] [Nonempty α] (w : Str d) :
    unif (Fin d → F2 → α) = (unif _).bind fun σ => law fun σ' => table w σ σ' := by
  refine .trans (law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun Γ => (pick w Γ, pick (w + 1) Γ), fun p => ?_,
    fun Γ => ?_⟩)).symm (law_prod fun p : _ × _ => table w p.1 p.2)
  · exact Prod.ext (pick_table ..) (funext fun j => by simp [pick, table])
  · have other : ∀ a b : F2, ¬a = b → b + 1 = a := by decide
    funext j γ
    by_cases h : γ = w j
    · simp [pick, table, h]
    · simp [pick, table, h, other _ _ h]

end

/-! ## Construction 6.2 -/

variable (W) in
/-- A tag is mapped to a table of labels, two for each bit of the plaintext, and to a seed for the coins of the function. -/
structure Labelling where
  {d : Length}
  {K : KeySpace}
  G : Generator Tag
  plain : Coding W d
  F : PuncturablePRF Tag (fun n => (Fin (d n) → F2 → Seed n) × Seed n) K

namespace Labelling
variable (L : Labelling W) {n : ℕ}

abbrev Labels (n : ℕ) : Type := Fin (L.d n) → Seed n

/-- The program `E[κ]`. A ciphertext is a tag and one label for each bit of the plaintext. -/
def encryptor (κ : L.K.Key n) : W n × Seed n → Tag n × L.Labels n
  | (w, ρ) => (L.G ρ, pick (L.plain.write w) (L.F.eval (κ, L.G ρ)).1)

end Labelling

variable (W) in
/-- What goes into `Gen` and `Enc`. -/
structure Encryptor extends Labelling W where
  {pk ciphertext : Length}
  iO : Obfuscator @toLabelling.encryptor pk
  text : Coding (fun n => Tag n × toLabelling.Labels n) ciphertext
  text_unif : ∀ n, (law fun c : Tag n × toLabelling.Labels n => text.write c) = unif _

/-- The public key is an obfuscation of `E[κ]`, and the master key is `κ`. -/
abbrev Encryptor.publicKeys (E : Encryptor W) : PublicKeys W where
  pk := E.pk
  ciphertext := E.ciphertext
  gen := ⟨fun n => do let κ ← unif (Seed n); let pk ← E.iO.obfuscate (.inl κ); pure (pk, κ), by polytime⟩
  encrypt := ⟨fun (pk, w) => law fun ρ => E.text.write (E.iO.run (pk, w, ρ)), by polytime⟩

/-- What a function key needs to evaluate `f`: coins that come from a seed, and an output for malformed ciphertexts. -/
structure Evaluator (f : ∀ {n}, Φ n → W n → Law (O n)) where
  {a b : Length}
  coins : Coins (fun n (p : Φ n × W n) => f p.1 p.2) a
  G : Generator fun n => Str (a n)
  output : Coding O b

variable {f : ∀ {n}, Φ n → W n → Law (O n)} (E : Encryptor W) (V : Evaluator @f) {n : ℕ}

/-- `Apply`: recognize the labels by their images `Y` under the generator, and evaluate the function on the bits they stand for. -/
def evaluate (φ : Φ n) (Y : Fin (E.d n) → F2 → Tag n) (u : Seed n) (σ : E.Labels n) : O n :=
  if ∀ j, ∃ γ, E.G (σ j) = Y j γ then V.coins.run ((φ, E.plain.read fun j => if E.G (σ j) = Y j 0 then 0 else 1), V.G u)
  else V.output.read 0

variable (O) in
/-- What a function key does on one special tag. It has either its own `Y` and `u`, or labels and an output for them. -/
abbrev Rule (n : ℕ) : Type := (Fin (E.d n) → F2 → Tag n) × Seed n ⊕ E.Labels n × O n

/-- The rule that a function key follows on all other tags, when the pseudorandom function has the value `(Γ, u)`. -/
def usualRule : (Fin (E.d n) → F2 → Seed n) × Seed n → Rule O E n
  | (Γ, u) => .inl (fun j γ => E.G (Γ j γ), u)

/-- The output on the labels `σ`, under a rule. -/
def follow (φ : Φ n) (σ : E.Labels n) : Rule O E n → O n
  | .inl (Y, u) => evaluate E V φ Y u σ
  | .inr (σ', o) => if ∀ j, E.G (σ j) = E.G (σ' j) then o else V.output.read 0

/-- The programs `Q[κ, f]` and `Q[κ, f, c, o]`, and the variant that occurs between them in the proof. -/
def decryptor : E.K.Key n × Φ n × Option (Tag n × Rule O E n) → Tag n × E.Labels n → O n
  | (κ, φ, special), (τ, σ) =>
    follow E V φ σ (special.elim (usualRule E (E.F.eval (κ, τ))) fun (τ', rule) =>
      if τ = τ' then rule else usualRule E (E.F.eval (κ, τ)))

theorem evaluate_time : PTime (ext enc fun n => Φ n × (Fin (E.d n) → F2 → Tag n) × Seed n × E.Labels n)
    fun p => evaluate E V p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  unfold evaluate
  ptime

theorem follow_time : PTime (ext enc fun n => Φ n × E.Labels n × Rule O E n) fun p => follow E V p.2.1 p.2.2.1 p.2.2.2 := by
  have := evaluate_time E V
  unfold follow
  ptime

theorem decryptor_time : PTime (ext enc fun n => (E.K.Key n × Φ n × Option (Tag n × Rule O E n)) × Tag n × E.Labels n)
    fun p => decryptor E V p.2.1 p.2.2 := by
  have := follow_time E V
  simp only [decryptor, usualRule]
  ptime

/-! ## The proof of Proposition 6.1 -/

/-- If the labels that `w` does not pick have no preimages, then only `w` can be recognized. -/
theorem evaluate_table (φ : Φ n) (w : W n) (σ σ' : E.Labels n) (u : Seed n) {Y : Fin (E.d n) → Tag n}
    (outside : ¬∃ j s, Y j = E.G s) :
    evaluate E V φ (table (E.plain.write w) (fun j => E.G (σ' j)) Y) u σ =
      follow E V φ σ (.inr (σ', V.coins.run ((φ, w), V.G u))) := by
  have hit (j γ) : E.G (σ j) = table (E.plain.write w) (fun j => E.G (σ' j)) Y j γ ↔
      γ = E.plain.write w j ∧ E.G (σ j) = E.G (σ' j) := by
    have : E.G (σ j) ≠ Y j := fun eq => outside ⟨j, _, eq.symm⟩
    unfold table
    split_ifs with h <;> simp only [h, this, true_and, false_and]
  have bit : ∀ b : F2, (if 0 = b then 0 else 1) = b := by decide
  simp only [evaluate, follow, hit, exists_eq_left]
  split_ifs with all
  · simp only [all, and_true, bit, Coding.read_write]
  · rfl

variable {size : Length} (Q : Obfuscator (fun {n} => decryptor (n := n) E V) size)

/-- What a distinguisher sees: the public key, a ciphertext and a function key. -/
def view (κ : E.K.Key n) (φ : Φ n) (c : Tag n × E.Labels n) (special : Option (Tag n × Rule O E n)) :
    Law (Str (E.pk n) × Str (E.ciphertext n) × Str (size n)) := do
  let pk ← E.iO.obfuscate κ
  let K ← Q.obfuscate (κ, φ, special)
  pure (pk, E.text.write c, K)

variable {E V} (φ : ∀ n, Φ n) (w : ∀ n, W n)

/-- Obfuscation hides any change to the two programs that keeps their functions. -/
theorem view_congr {κ κ' : ∀ n, E.K.Key n} {c : ∀ n, Tag n × E.Labels n} {s s' : ∀ n, Option (Tag n × Rule O E n)}
    (same : ∀ᶠ n in atTop, ∀ x, E.encryptor (κ n) x = E.encryptor (κ' n) x)
    (same' : ∀ᶠ n in atTop, ∀ x, decryptor E V (κ n, φ n, s n) x = decryptor E V (κ' n, φ n, s' n) x) :
    (fun n => view E V Q (κ n) (φ n) (c n) (s n)) ≋ fun n => view E V Q (κ' n) (φ n) (c n) (s' n) :=
  (E.iO.hides κ κ' same).both (Q.hides _ _ same') (fun n pk K => (pk, E.text.write (c n), K)) (by advice [c])

/-- An honest encryption, beside a function key whose special rule depends on the ciphertext. -/
theorem honest_eq (n : ℕ) (special : Tag n × E.Labels n → Option (Tag n × Rule O E n)) :
    (do
      let (pk, msk) ← E.publicKeys.gen n
      let c ← E.publicKeys.encrypt (pk, w n)
      let K ← Q.obfuscate (.inl msk, φ n, special (E.text.read c))
      pure (pk, c, K)) = (do
      let κ ← E.K.gen n
      let ρ ← unif (Seed n)
      view E V Q κ (φ n) (E.encryptor κ (w n, ρ)) (special (E.encryptor κ (w n, ρ)))) := by
  simp only [view, KeySpace.gen, Law.bind_eq, Law.pure_eq, Law.bind_bind, Law.pure_bind, law_bind, Coding.read_write]
  refine Law.bind_congr _ fun κ => (Law.bind_comm ..).trans (Law.bind_congr _ fun ρ => Law.bind_congr_support _ fun pk mem => ?_)
  rw [E.iO.correct mem]

/-- Steps 1 to 3, which the two properties share. If the function key has a rule of its own for the tag of the ciphertext, then
the tag and the value of the pseudorandom function there may be made uniform. -/
theorem uniform_tag (rule : ∀ n, (Fin (E.d n) → F2 → Seed n) × Seed n → Rule O E n)
    (time : ∀ᶠ e in advised, PTime (ext e fun n => (Fin (E.d n) → F2 → Seed n) × Seed n) fun p => rule p.1 p.2)
    (hΦ : Bounded enc Φ) :
    (fun n => do
      let κ ← E.K.gen n
      let ρ ← unif (Seed n)
      view E V Q κ (φ n) (E.encryptor κ (w n, ρ)) (some (E.G ρ, rule n (E.F.eval (κ, E.G ρ))))) ≋
    (fun n => do
      let τ ← unif (Tag n)
      let κ ← E.K.gen n
      let σ ← unif (E.Labels n)
      let u ← unif (Seed n)
      let σ' ← unif (E.Labels n)
      view E V Q κ (φ n) (τ, σ) (some (τ, rule n (table (E.plain.write (w n)) σ σ', u)))) := by
  have := E.plain.bounded
  let game (n κ τ) (y : (Fin (E.d n) → F2 → Seed n) × Seed n) :=
    view E V Q κ (φ n) (τ, pick (E.plain.write (w n)) y.1) (some (τ, rule n y))
  calc _
    _ ≋ (fun n => do let κ ← E.K.gen n; let τ ← unif (Tag n); game n κ τ (E.F.eval (κ, τ))) :=
      .fix fun κ _ => E.G.secure.replace (by advice [κ, φ, w, time])
    _ ≋ (fun n => do let τ ← unif (Tag n); let κ ← E.K.gen n; game n κ τ (E.F.eval (κ, τ))) := .of_eq (by reorder)
    _ ≋ (fun n => do let τ ← unif (Tag n); let κ ← E.K.gen n; let y ← unif _; game n κ τ y) := by
      -- The tag is outside the image of the generator, so neither program evaluates the function there.
      refine .fix_unless E.G.sparse fun τ _ outside => E.F.replace τ (by advice [τ, φ, w, time])
        fun κ κ' y agree => view_congr Q φ (outside.mono fun n outside x => ?_) (.of_forall fun n x => ?_)
      · simp only [Labelling.encryptor, agree n (E.G x.2) fun eq => outside ⟨_, eq.symm⟩]
      · by_cases h : x.1 = τ n
        · simp only [decryptor, Option.elim, ite_eq_left h]
        · simp only [decryptor, agree n _ h]
    _ ≋ _ := .fix fun τ _ => .fix fun κ _ => .of_eq fun n => by
      rw [unif_prod, law_table (E.plain.write (w n))]
      reorder [game, pick_table]

/-- The function keys of Construction 6.2 have the three properties. -/
def functionKeys (hΦ : Bounded enc Φ) : FunctionKeys E.publicKeys @f size where
  keyGen := ⟨fun (κ, φ) => Q.obfuscate (.inl κ, φ, none), by polytime⟩
  program := ⟨fun (κ, φ, c, o) => Q.obfuscate (.inl κ, φ, some ((E.text.read c).1, .inr ((E.text.read c).2, o))), by polytime⟩
  decrypt := ⟨fun (K, c) => Q.run (K, E.text.read c), by polytime⟩
  programming mem := (Q.correct mem _).trans (by simp [decryptor, follow])
  pseudorandomness φ w o := by
    have := E.plain.bounded
    have := V.output.bounded
    refine (Alike.of_eq fun n => honest_eq Q φ w n fun c => some (c.1, .inr (c.2, o n))).trans <|
      (uniform_tag Q φ w (fun n y => .inr (pick (E.plain.write (w n)) y.1, o n)) (by advice [w, o]) hΦ).trans (.of_eq fun n => ?_)
    dsimp only
    rw [← E.text_unif, law_prod]
    reorder [view, KeySpace.gen, pick_table, Coding.read_write]
  simulation φ w := by
    have := E.plain.bounded
    calc _
      _ ≋ _ := Alike.of_eq fun n => honest_eq Q φ w n fun _ => none
      -- The usual rule for the tag of the ciphertext is written into the function key.
      _ ≋ (fun n => do
          let κ ← E.K.gen n
          let ρ ← unif (Seed n)
          view E V Q κ (φ n) (E.encryptor κ (w n, ρ)) (some (E.G ρ, usualRule E (E.F.eval (κ, E.G ρ))))) :=
        .fix fun κ _ => .fix fun ρ _ => view_congr Q φ (.of_forall fun _ _ => rfl) <| .of_forall fun n x => by
          by_cases h : x.1 = E.G (ρ n) <;> simp [decryptor, h]
      _ ≋ _ := uniform_tag Q φ w (fun _ => usualRule E) (by advice) hΦ
      _ ≋ (fun n => do
          let τ ← unif (Tag n)
          let κ ← E.K.gen n
          let σ ← unif (E.Labels n)
          let r ← unif (Str (V.a n))
          view E V Q κ (φ n) (τ, σ) (some (τ, .inr (σ, V.coins.run ((φ n, w n), r))))) :=
        .fix fun τ _ => .fix fun κ _ => .fix fun σ _ => ?_
      _ ≋ _ := .of_eq fun n => by
        dsimp only
        rw [← E.text_unif, law_prod, V.coins.eq n (φ n, w n)]
        reorder [view, KeySpace.gen, Coding.read_write]
    let game (n rule) := view E V Q (κ n) (φ n) (τ n, σ n) (some (τ n, rule))
    calc _
      -- The labels that are not in the ciphertext occur only under the generator.
      _ ≋ (fun n => do
          let u ← unif (Seed n)
          let Y ← unif (Fin (E.d n) → Tag n)
          game n (.inl (table (E.plain.write (w n)) (fun j => E.G (σ n j)) Y, u))) :=
        .fix fun u _ => (E.G.secure_many E.d).replace (by advice [τ, κ, σ, u, φ, w])
          fun n => (unif _).bind_congr fun σ' => congrArg (fun Y => game n (.inl (Y, u n)))
            (funext fun j => funext fun γ => apply_ite (fun s : Seed n => E.G s) ..)
      -- Their images now have no preimages, so the key is in effect programmed.
      _ ≋ (fun n => do let u ← unif (Seed n); game n (.inr (σ n, V.coins.run ((φ n, w n), V.G u)))) := by
        refine .fix fun u _ => .trans ?_ (.of_eq fun n => (unif (Fin (E.d n) → Tag n)).bind_const _)
        refine .fix_unless (rare_exists E.d E.G.sparse) fun Y _ outside =>
          view_congr Q φ (.of_forall fun _ _ => rfl) (outside.mono fun n outside x => ?_)
        simp only [decryptor, Option.elim]
        split_ifs
        exacts [evaluate_table E V _ _ _ _ _ outside, rfl]
      _ ≋ _ := V.G.secure.replace (by advice [τ, κ, σ, φ, w])

end Keys

/-- **Proposition 6.1.** The scheme is compact: `Gen` and `Enc` are chosen before the family of functions, which may therefore
encrypt under the same scheme. -/
theorem Assumptions.programmable_keys (h : Assumptions) {d : Length} (plain : Coding W d) :
    ∃ E : PublicKeys W, ∀ (Φ O : ℕ → Type) [∀ n, Coded (Φ n)] [∀ n, Coded (O n)] (f : ∀ {n}, Φ n → W n → Law (O n)),
      (PSample (ext enc fun n => Φ n × W n) fun p => f p.2.1 p.2.2) → Bounded enc Φ → Writable O →
      ∃ length, Nonempty (FunctionKeys E @f length) := by
  have := plain.bounded
  obtain ⟨G⟩ := h.generator Tag
  obtain ⟨_, ⟨F⟩⟩ := h.puncturable Tag fun n => (Fin (d n) → F2 → Seed n) × Seed n
  generalize (⟨G, plain, F⟩ : Keys.Labelling W) = L
  obtain ⟨_, text, text_unif⟩ := exists_coding_unif fun n => Tag n × L.Labels n
  obtain ⟨_, ⟨seeds⟩⟩ := writable (X := Seed) fun _ => 0
  obtain ⟨_, ⟨iO⟩⟩ := h.obfuscator @L.encryptor (plain.prod seeds) text.writable
  generalize (⟨L, iO, text, text_unif⟩ : Keys.Encryptor W) = E
  refine ⟨E.publicKeys, fun Φ O _ _ f time hΦ ⟨_, ⟨output⟩⟩ => ?_⟩
  have := output.bounded
  obtain ⟨a, ⟨coins⟩⟩ := exists_coins (f := fun n (p : Φ n × W n) => f p.1 p.2) time
  obtain ⟨G'⟩ := h.generator fun n => Str (a n)
  generalize (⟨coins, G', output⟩ : Keys.Evaluator @f) = V
  obtain ⟨_, ⟨Q⟩⟩ := h.obfuscator (fun {n} => Keys.decryptor (n := n) E V) E.text.writable output.writable
    (Keys.decryptor_time E V)
  exact ⟨_, ⟨Keys.functionKeys Q hΦ⟩⟩

end Deniable
