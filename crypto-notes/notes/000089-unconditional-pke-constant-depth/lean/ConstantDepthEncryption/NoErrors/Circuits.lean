import ConstantDepthEncryption.Background.Schemes
import ConstantDepthEncryption.NoErrors.Distance

/-!
# The tree is not too tall for Alice and Bob (Lemma 8.2)

They can go down the tree in constant depth because a leaf depends only on the choices along one path, which fit in a lookup
table. Alice can come back up because her ORs merge into one.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography

variable {F : Type} [Field F] [Fintype F] {L : List (Level F)} {m w : ℕ} {β : ℝ}

/-! ## Trees as bit strings -/

open Classical in
/-- An element of a small set is written as its indicator vector. -/
@[reducible] def indicatorBits (X : Type) [Finite X] : Bits X := ⟨X, fun i x => if x = i then 1 else 0⟩

theorem bit_indicator {X : Type} [Finite X] (i x : X) : (indicatorBits X).bit i x = 1 ↔ x = i := by simp [bit]

theorem faithful_indicator (X : Type) [Finite X] : @Faithful X (indicatorBits X) :=
  @Faithful.mk X (indicatorBits X) fun x y same => (bit_indicator y x).1 ((congrFun same y).trans ((bit_indicator y y).2 rfl))

instance (r : Rule F) : Bits r.Mask := indicatorBits _

instance (r : Rule F) : Faithful r.Mask := faithful_indicator _

/-- A key tree is written as all its masks. -/
instance KeyTree.bits : ∀ L : List (Level F), Bits (KeyTree L)
  | [] => (inferInstance : Bits Unit)
  | l :: L => letI := KeyTree.bits L; (inferInstance : Bits (l.Mask × (l.points → KeyTree L)))

instance KeyTree.faithful : ∀ L : List (Level F), Faithful (KeyTree L)
  | [] => (inferInstance : Faithful Unit)
  | l :: L => have := KeyTree.faithful L; (inferInstance : Faithful (l.Mask × (l.points → KeyTree L)))

theorem len_keyTree_le (L : List (Level F)) : len (KeyTree L) ≤ guesses L := by
  induction L with
  | nil => exact len_unit.le
  | cons l L ih =>
    calc len (l.Mask × (l.points → KeyTree L)) = Nat.card l.Mask + Nat.card l.points * len (KeyTree L) := by
          rw [len_prod, len_fun, Fintype.card_eq_nat_card]; rfl
      _ ≤ Nat.card l.Mask + Nat.card l.Mask * (Nat.card l.points * guesses L) :=
          Nat.add_le_add_left ((Nat.mul_le_mul_left _ ih).trans (Nat.le_mul_of_pos_left _ Nat.card_pos)) _
      _ = guesses (l :: L) := by rw [guesses]; ring

instance Sharings.bits : ∀ L : List (Level F), Bits (Sharings L)
  | [] => (inferInstance : Bits Unit)
  | l :: L => letI := Sharings.bits L; (inferInstance : Bits (l.Mask → (Bool → l.points → Bool) × (l.points → Sharings L)))

/-! ## Alice -/

theorem drawKeyTree_shallow (fits : Fits L m β) : ShallowLaw (m ^ 3) 3 (drawKeyTree m L) := by
  induction L with
  | nil => exact .pure .wiring
  | cons l L ih =>
    exact ShallowRandom.prod (rounded_shallow (by have := fits.height_le; omega) ((card_support_unif _).trans fits.masks) id)
      (.pi fun _ : l.points => ih fits.tail)

/-- A path is selected if one bit of the secret key for each level is 1. -/
theorem exists_bits_selects : ∀ (L : List (Level F)) (u : Path L),
    ∃ guess : Fin L.length → Idx (KeyTree L), ∀ T, Selects L T u ↔ ∀ c, bit (guess c) T = 1
  | [], _ => ⟨Fin.elim0, fun _ => iff_of_true trivial fun c => c.elim0⟩
  | _ :: L, (h, x, u) =>
    let ⟨guess, iff⟩ := exists_bits_selects L u
    ⟨Fin.cons (.inl h) fun c => .inr ⟨x, guess c⟩, fun (τ, T) =>
      (and_congr (bit_indicator h τ).symm (iff (T x))).trans (Iff.trans (by rfl) Fin.forall_fin_succ.symm)⟩

theorem selects_shallow (low : L.length ≤ w) (u : Path L) : Shallow w 1 (Selects L · u) :=
  let ⟨guess, iff⟩ := exists_bits_selects L u
  (Shallow.all (by simpa using low) fun c => .input (guess c)).congr iff

/-- A claim about a leaf is true if some selected path makes it. -/
theorem publicKey_shallow (low : L.length ≤ w) (paths : Nat.card (Path L) ≤ w) : ShallowMap w 2 (publicKey L 1) := by
  refine .pi fun u => shallowMap_bool.2 ((Shallow.any (ι := {u' // leafOf L u' = leafOf L u ∧ claimed L 1 u' = claimed L 1 u})
    ((Finite.card_subtype_le _).trans paths) fun u' => selects_shallow low u'.1).congr fun T => ?_)
  simp only [publicKey, truthValues, decide_eq_true_eq]
  constructor
  · obtain ⟨u', selected, leaf⟩ := exists_selects L T (leafOf L u)
    exact fun claim => ⟨⟨u', leaf, by rw [selected.claimed_eq, leaf, claim]⟩, selected⟩
  · rintro ⟨⟨u', leaf, claim⟩, selected⟩
    rw [← claim, ← leaf, selected.claimed_eq]

/-- Decryption is an AND over the executions of one OR over the paths. -/
theorem decrypt_shallow (low : L.length ≤ w) (paths : Nat.card (Path L) ≤ w) (executions : m ≤ w) :
    ShallowMap w 4 (Function.uncurry (basicScheme L m).dec) := by
  have once (ρ : Fin m) : Shallow w 3 fun z : KeyTree L × (Fin m → Path L → Bool) => decrypt L z.1 (z.2 ρ) = true := by
    simp only [decrypt, decide_eq_true_eq]
    exact .any paths fun u => ((selects_shallow low u).comp_wiring Prod.fst).and (.wire _)
  exact (Shallow.all (by simpa using executions) once).decide.some

/-! ## Bob -/

theorem prepareAll_shallow (fits : Fits L m β) : ShallowLaw (m ^ 3) 7 (prepareAll m L) := by
  induction L with
  | nil => exact .pure .wiring
  | cons l L ih =>
    exact ShallowLaw.image (e := 0) (Z := Fin m → l.Mask → (Bool → l.points → Bool) × (l.points → Sharings L))
      (ShallowRandom.pi fun _ : l.Mask => .prod (dealer_shallow fits.root) (.pi fun _ : l.points => ih fits.tail)) .wiring

/-- The share at the end of a path is determined by the bit and by two prepared bits for each level. -/
theorem exists_bits_share (L : List (Level F)) (u : Path L) : ∃ along : Sharings L → Fin L.length → Bool → Bool,
    IsProj along ∧ ∀ b, (share L b · u).FactorsThrough along := by
  induction L with
  | nil => exact ⟨fun _ => Fin.elim0, .const _, fun _ _ _ _ => rfl⟩
  | cons l L ih =>
    obtain ⟨h, x, u⟩ := u
    obtain ⟨along, wiring, determines⟩ := ih u
    let along' (X : l.Mask → (Bool → l.points → Bool) × (l.points → Sharings L)) : Fin (L.length + 1) → Bool → Bool :=
      Fin.cons (fun σ => (X h).1 σ x) (along ((X h).2 x))
    refine ⟨along', (by fun_prop : IsProj along'), fun b X Y same => ?_⟩
    obtain ⟨here, below⟩ := Fin.cons_inj.1 same
    simp only [share, congrFun here b, determines _ below]

theorem ciphertext_shallow (fits : Fits L m β) :
    ShallowMap m 2 fun z : ((Path L → Bool) × Bool) × Sharings L => ciphertext L z.1.1 z.1.2 z.2 := .pi fun u => by
  obtain ⟨along, wiring, determines⟩ := exists_bits_share L u
  have table : ShallowMap m 0 fun z : ((Path L → Bool) × Bool) × Sharings L => (along z.2, z.1.1 u, z.1.2) := .wiring
  refine shallowMap_bool.2 (table.lookup (by simpa [pow_succ] using fits.height) (by have := fits.height_le; simp; omega) ?_)
  intro z z' same
  simp only [Prod.mk.injEq] at same
  simp only [ciphertext, same.2, determines _ same.1]

/-- **Lemma 8.2.** Key generation has depth 5, encryption has depth 9 and decryption has depth 4, for a tree of any height. -/
theorem error_free_shallow (fits : Fits L m β) : ShallowScheme (m ^ 3) 5 9 4 (errorFreeScheme L m) := by
  have wide : m ≤ m ^ 3 := Nat.le_self_pow (by omega) m
  have low : L.length ≤ m ^ 3 := by have := fits.height_le; omega
  have paths := fits.paths.trans wide
  have := Fintype.ofFinite (Path L)
  exact {
    gen := (drawKeyTree_shallow fits).image ((publicKey_shallow low paths).prodMk .wiring)
    enc := (prepareAll_shallow fits).ignoring.map (e := 2) (.pi fun ρ =>
      ((ciphertext_shallow fits).mono wide le_rfl).comp_wiring fun z : _ × (Fin m → Sharings L) => (z.1, z.2 ρ))
    dec := decrypt_shallow low paths wide
    short := ⟨by simpa using paths, (len_keyTree_le L).trans (fits.guesses_lt.le.trans wide), by
      simpa [pow_three] using Nat.mul_le_mul_left m (fits.paths.trans m.le_mul_self)⟩ }

end ConstantDepthEncryption
