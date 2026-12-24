import NoAdvice.Method.ContextFirst
import NoAdvice.PublicKeys.KeyTrees
import ThreeXors.PublicKeys.CompressingObfuscator.ObfuscatorsAndGenerators

/-! # Obfuscators and generators, for algorithms

The theorems of this part first choose a scheme, for every parameter a : α. Then they say that it is secure in every
*context*: a type γ of parameters with inputs, together with a computed map ψ : γ → α. So the scheme does not depend on
the assumption from which its security will be derived. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice
open Pke Pke.Keys Unif

variable {α : Type} {e : α → Unif.Tree}

/-- The description of a circuit with l inputs, s gates and s outputs. -/
abbrev Desc (l s : ℕ) : Type := V (4 * (l + s + s) ^ 2)

/-- The two descriptions compute the same function. -/
def SameFunction (l s : ℕ) (c c' : Desc l s) : Prop :=
  Notions.Description.run (n := l) (s := s) (m := s) c = Notions.Description.run (n := l) (s := s) (m := s) c'

/-- No algorithm finds two descriptions of one function whose obfuscations it can tell apart. -/
def HidesCircuits [HasInput α] (e : α → Unif.Tree) {l s r b : α → ℕ} (O : ∀ a, Obf (l a) (s a) (r a) (b a)) : Prop :=
  Secure (sub (ext e fun a => Desc (l a) (s a) × Desc (l a) (s a)) fun p => SameFunction (l p.1) (s p.1) p.2.1 p.2.2)
    (fun p => law fun ρ => (O p.1.1).obf (p.1.2.1, ρ)) fun p => law fun ρ => (O p.1.1).obf (p.1.2.2, ρ)

/-- The randomized encoding E hides from algorithms everything about x but `g x`. -/
def HidesInput [HasInput α] (e : α → Unif.Tree) {X Y Ω Z : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Z a)]
    [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] (g : ∀ a, X a → Y a) (E : ∀ a, X a → Ω a → Z a) : Prop :=
  Secure (sub (ext e fun a => X a × X a) fun p => g p.1 p.2.1 = g p.1 p.2.2) (fun p => law (E p.1.1 p.1.2.1))
    fun p => law (E p.1.1 p.1.2.2)

/-- The obfuscator handles circuits with c gates, its size M is c times below that of a truth table, and it never
errs. -/
def Saves {l s r b : ℕ} (O : Obf l s r b) (M c : ℕ) : Prop := c ≤ s ∧ c * M ≤ 2 ^ l ∧ O.Errs 0

theorem Saves.mono {l s r b M c c' : ℕ} {O : Obf l s r b} (h : Saves O M c) (le : c' ≤ c) : Saves O M c' :=
  ⟨le.trans h.1, (Nat.mul_le_mul_right _ le).trans h.2.1, h.2.2⟩

/-- A map with one argument stays computed when the parameter is computed from another one. -/
theorem ptime_along {α' : Type} {e' : α' → Unif.Tree} {ι : α → Type} [∀ a, Coded (ι a)] {β : (Σ a, ι a) → Type}
    [∀ p, Coded (β p)] {f : ∀ p, β p} (h : PTime (ext e ι) f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    PTime (ext e' fun a => ι (φ a)) fun p => f ⟨φ p.1, p.2⟩ :=
  h.pull (fun p : Σ a, ι (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map ι)

/-- The elements of a space of strings can be drawn. -/
theorem coins_of_space {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]
    [∀ a, AddCommGroup (X a)] [∀ a, LinearBits (X a)] [∀ a, Finite (X a)] (h : PSpace e X) : Coins e X :=
  let ⟨n, φ, hn, hφ⟩ := h.exists_rename
  Coins.map (Ω := fun a => V (n a)) (by ptime) (fun a => (φ a).symm) hφ.bwd
    fun a => law_bijective (φ a).symm.bijective

/-- The first n bits of a list. A public random string is a list, so that its length can be chosen last. -/
def prefixOf (n : ℕ) (y : List F2) : V n := fun i => y.getD i 0

theorem law_prefixOf {n B : ℕ} (le : n ≤ B) : (law fun y : V B => prefixOf n (List.ofFn y)) = unif _ :=
  Eq.trans (law_congr fun y => funext fun i => by simp [prefixOf, i.2.trans_le le, Fin.castLE])
    (law_restrict (Fin.castLE_injective le))

theorem prefixOf_prefixOf {n B : ℕ} (le : n ≤ B) (x : V n) : prefixOf n (List.ofFn (prefixOf B (List.ofFn x))) = x :=
  funext fun i => by simp [prefixOf, i.2.trans_le le]

theorem pr_of_unif {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {f : A → B} (h : law f = unif B)
    (E : B → Prop) : ((unif A).pr fun x => E (f x)) = (unif B).pr E := congrArg (·.pr E) h

/-- A pair is rarely bad if its first part rarely is, and after a good first part the second rarely is. -/
theorem pr_pair_le_add {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {bad : A × B → Prop}
    (good : A → Prop) {p q : ℝ} (pos : 0 ≤ q) (first : ((unif A).pr fun x => ¬good x) ≤ p)
    (second : ∀ x, good x → ((unif B).pr fun y => bad (x, y)) ≤ q) : (unif (A × B)).pr bad ≤ p + q := by
  classical
  refine le_trans ?_ (add_le_add first le_rfl)
  rw [pr_unif_prod, Law.pr_eq (unif A), ← Law.ex_const (unif A) q, ← Law.ex_add]
  refine Law.ex_mono _ fun x => ?_
  split_ifs with ok
  exacts [(second x ok).trans (zero_add _).ge, (Law.pr_le_one ..).trans (le_add_of_nonneg_right pos)]

/-- The seed of a pseudorandom generator cannot be guessed: otherwise one could test for the output at the seed 0. -/
theorem Generator.negligible_seed [HasInput α] {n : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2} (h : LooksUniform e G)
    (hn : PTime e n) (time : PTime (ext e fun a => V (n a)) fun p => G p.1 p.2) :
    Negligible e fun a => 1 / 2 ^ n a := by
  refine ((Secure.test h fun a y => y = G a 0).mul (.const 2)).mono fun a => ?_
  have real : (unif (V (n a))).pr (· = 0) ≤ (law (G a)).pr (· = G a 0) :=
    Law.pr_mono (unif _) fun _ eq => congrArg _ eq
  have := le_abs_self ((law (G a)).pr (· = G a 0) - (unif _).pr (· = G a 0))
  simp only [pr_unif_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← div_div] at real this ⊢
  linarith

/-- One bit of stretch gives a generator into any space of polynomial length. -/
theorem Generator.exists_stretch {n : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2} {Y : α → Type} [∀ a, Bits (Y a)]
    [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)] [∀ a, Finite (Y a)]
    (hn : PTime e n) (time : PTime (ext e fun a => V (n a)) fun p => G p.1 p.2) (hY : PSpace e Y) :
    ∃ H : ∀ a, V (n a) → Y a, PTime (ext e fun a => V (n a)) (fun p => H p.1 p.2) ∧
      ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
        (LooksUniform e' fun x => G (ψ x)) → LooksUniform e' fun x => H (ψ x) := by
  obtain ⟨L, φ, hL, hφ⟩ := hY.exists_rename
  refine ⟨fun a k => (φ a).symm (Pke.stream (G a) (L a) k), hφ.symm.ptime ?_, fun ψ hψ h => ?_⟩
  · have := (PSpace.cube hn).bounded
    unfold Pke.stream
    ptime
  · have := hn.pull ψ hψ
    exact Generator.image (Generator.stream h (hL.pull ψ hψ) (by ptime) (ptime_along time _ hψ))
      (fun x => (φ (ψ x)).symm) (fun _ => law_bijective (φ _).symm.bijective) (hφ.pull ψ hψ).bwd

end NoAdvice
