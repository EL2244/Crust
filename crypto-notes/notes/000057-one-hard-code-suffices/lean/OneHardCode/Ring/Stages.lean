import OneHardCode.Ring.Shares
import OneHardCode.Ring.Supplies
import OneHardCode.Garbling.Lines
import OneHardCode.Garbling.Independent
import OneHardCode.Garbling.FewerShares

/-!
# The stages of Step 2, for all large sizes

Each lemma at one size is applied with the parameters of the file `Numbers`. An object *within the bounds* `C` has a list of
`2 ^ (C * s)` entries and relations of length `2 ^ cost C s`. Each stage raises `C` in a way that does not depend on what the
entries are. That matters, because the entries are chosen last: the ring needs families with more members than the list has entries.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Filter Fintype

/-! ## The objects -/

/-- What a list consists of, at each size: a space of feasibly many bits, with a set of noise terms that can be shared. -/
structure Entries : Type 1 where
  V : ℕ → Type
  [group : ∀ s, AddCommGroup (V s)]
  [module : ∀ s, Module F2 (V s)]
  [finite : ∀ s, Finite (V s)]
  noise : ∀ s, Set (V s)
  splittable : ∀ s, Splittable (noise s)
  bits : ∃ b, AtMostLinear b ∧ ∀ s, dim (V s) = 2 ^ b s

attribute [instance] Entries.group Entries.module Entries.finite

/-- Matrices of side `2 ^ (A * s)`, with noise of rank `2 ^ r s`. -/
abbrev matrices (A : ℕ) (r : ℕ → ℕ) : Entries where
  V s := Square (A * s)
  noise s := lowRank (2 ^ (A * s)) (2 ^ r s)
  splittable _ := splittable_lowRank _ _
  bits := ⟨fun s => A * s + A * s, by at_most_linear, by simp [pow_add]⟩

/-- Families of `2 ^ (Q * s)` members, with noise in each member. -/
abbrev Entries.families (E : Entries) (Q : ℕ) : Entries where
  V s := Fin (2 ^ (Q * s)) → E.V s
  noise s := {J | ∀ q, J q ∈ E.noise s}
  splittable s := (E.splittable s).pi _
  bits :=
    let ⟨b, linear, size⟩ := E.bits
    ⟨fun s => Q * s + b s, (AtMostLinear.id.const_mul Q).add linear, by simp [pow_add, size]⟩

/-- The condition (Sparse-pad). -/
def SparseMasks (E : Entries) (χ : ℕ) : Prop := Negligibly fun s => SparseMask (E.noise s) (Fin (2 ^ (χ * s))) (few s + 1)

/-- Pads can be sealed under a short key. -/
def SealedPads (E : Entries) (C : ℕ) : Prop :=
  Negligibly fun s ε => ∀ (Name : Type) [Fintype Name], card Name ≤ 2 ^ s →
    Sealed (E.noise s) Name (segments s * s) (C * s) (cost C s) ε

/-- There are sharings with `2 ^ t s` shares. If `uniform` holds, their lists look uniform. -/
def Sharings (E : Entries) (uniform : Prop) (t : ℕ → ℕ) (C : ℕ) : Prop :=
  Negligibly fun s ε => Nonempty (Sharing (E.noise s) uniform (t s) (C * s) (cost C s) ε)

/-- The garbling can afford sharings with `2 ^ gateInputs s` shares. -/
abbrev gateInputs (s : ℕ) : ℕ := Nat.log 2 s ^ 2 + 2

/-- There are pads whose relation is independent of the list. If `uniform` holds, the list is uniform. -/
def IndependentPads (E : Entries) (uniform : Prop) (C : ℕ) : Prop :=
  Negligibly fun s ε => Nonempty (IndependentPad (E.noise s) uniform (C * s) (cost C s) ε)

/-- There are lists of `s²`-tuples that look uniform and have a short relation. -/
def HiddenRelations (E : Entries) (C : ℕ) : Prop :=
  Negligibly fun s => HiddenRelation {J : Fin (s * s) → E.V s | ∀ i, J i ∈ E.noise s} (2 ^ (C * s)) (2 ^ cost C s)

/-! ## Garbling -/

/-- Sparse pads can be sealed. -/
theorem sealing (ciphers : SparseCiphers) (χ : ℕ) : ∃ C, ∀ {E}, SparseMasks E χ → SealedPads E C := by
  obtain ⟨C, le, ciphers⟩ := ciphers (χ + 2)
  refine ⟨2 * C, fun masks => reduce masks ciphers (loss := fun s => 2 * (C * s)) (by at_most_linear) ?_⟩
  filter_upwards [eventually_large C, eventually_large 1] with s large one ε δ δ' le le' mask cipher Name _ names
  replace names : card Name ≤ 2 ^ (1 * s) := by simpa using names
  have entries := (card_fin (2 ^ (χ * s))).le
  replace cipher := cipher Name _ _ (Exponent.mono names size_le) (Exponent.mono entries size_le) (one.few_succ_le (by omega))
  exact (sealed (Hides.mono mask le) (cipher.mono le_rfl le_rfl le') (Exponent.mono entries size_le)
    (Exponent.mono names size_le) large.hundred large.cheap).mono (mul_assoc _ _ _).ge (mul_cost_le 2) le_rfl

/-- **Sharing along lines** (Lemma 15.7). There is a sharing with few shares, on a structured list. -/
theorem sharing_along_lines (χ : ℕ) : ∃ C, ∀ {E}, SparseMasks E χ → Sharings E False gateInputs C := by
  refine ⟨2 * (χ + 1), fun {E} masks => reduce masks masks (.const 1) ?_⟩
  filter_upwards [eventually_large 1, room_for_lines (χ + 1), eventually_ge_atTop 128] with s one room large ε δ _ le _ mask _
  have entries : card (Fin (2 ^ (χ * s))) < 2 ^ ((χ + 1) * s) :=
    (card_fin _).trans_lt (Nat.pow_lt_pow_right one_lt_two (by linarith))
  obtain ⟨S⟩ := sharing_of_lines mask (E.splittable s) entries (one.few_succ_le (C := 2 * (χ + 1)) (by omega))
    (by rw [add_mul]; omega) room
  exact ⟨S.mono (mul_assoc _ _ _).ge le_rfl (by linarith)⟩

/-- **Garbling** (Lemma 15.10). A sharing with few shares gives independent pads, and a uniform list stays uniform. -/
theorem garbling (ciphers : SparseCiphers) (labels : SelectedLabels) (χ C : ℕ) :
    ∃ C', ∀ {E uniform}, SparseMasks E χ → Sharings E uniform gateInputs C → IndependentPads E uniform C' := by
  obtain ⟨C', sealed⟩ := sealing ciphers χ
  obtain ⟨B, hB⟩ := exists_gt (C + C')
  refine ⟨64 * B, fun {E uniform} masks sharings => ?_⟩
  obtain ⟨b, linear, size⟩ := E.bits
  have both : Negligibly fun s ε => ∀ δ ≥ ε, Nonempty (Sharing (E.noise s) uniform (gateInputs s) (B * s) (cost B s) δ) ∧
      ∀ (Name : Type) [Fintype Name], card Name ≤ 2 ^ s → Sealed (E.noise s) Name (segments s * s) (B * s) (cost B s) δ :=
    reduce sharings (sealed masks) (.const 0) <| .of_forall fun s ε _ _ le le' ⟨S⟩ pads δ ge =>
      ⟨⟨S.mono size_le cost_le (by linarith)⟩, fun Name _ names => (pads Name names).mono size_le cost_le (by linarith)⟩
  refine reduce both labels (loss := fun s => 300 * (B * s) + b s) (by at_most_linear) ?_
  filter_upwards [eventually_large B, hintBits_fit] with s large ⟨hundred, _, pos, degree, few⟩ ε δ δ' le le' both
    ⟨K, _, _, bits, hint⟩
  obtain ⟨⟨S⟩, pads⟩ := both ε le
  replace few := few.trans large.fewBits_le
  replace degree := Exponent.mono (Exponent.any _) degree
  obtain ⟨pad⟩ := S.independentPad (t := Nat.log 2 s ^ 2) (m := 6 * hintBits s)
    (fun Name _ names => pads Name (Exponent.mono names large.sublinear))
    (hint _ _ ((Nat.le_mul_of_pos_right _ (by omega)).trans few) le') (by count_bits)
    ((Nat.mul_le_mul_right _ (by omega)).trans few) pos (size s ▸ Nat.two_pow_pos _) (size s).le large.hundred large.cheap
  exact ⟨pad.mono (mul_assoc _ _ _).ge (mul_cost_le 64) le_rfl⟩

/-! ## The ring -/

/-- Keep only some members of each family, and arrange them in tuples. -/
theorem IndependentPad.padsOnOneList {Q V : Type} [Fintype Q] [AddCommGroup V] [Module F2 V] [Finite V] {noise : Set V}
    {uniform : Prop} {a c : ℕ} {δ ε : ℝ} (pad : IndependentPad {J : Q → V | ∀ q, J q ∈ noise} uniform a c δ) (le : δ ≤ ε)
    (M T : Type) [Fintype M] [Fintype T] (enough : card (M × T) ≤ card Q) :
    PadsOnOneList {J : T → V | ∀ i, J i ∈ noise} pad.Entry M (2 ^ c) ε := by
  obtain ⟨member⟩ := Function.Embedding.nonempty_of_card_le enough
  let keep : (Q → V) →+ M → T → V := .mk' (fun U q i => U (member (q, i))) fun _ _ => rfl
  have onto : Function.Surjective keep := fun U =>
    ⟨Function.extend member (fun q => U q.1 q.2) 0,
      funext fun q => funext fun i => member.injective.extend_apply (fun q => U q.1 q.2) 0 (q, i)⟩
  refine ⟨pad.ideal.map fun Λ d => keep (Λ d), pad.relation.map fun F => (F.1, keep F.2), ?_, fun F' drawn => ?_⟩
  · exact ((pad.hidden.mono le).mask (σ' := fun x d => keep (x.1 d))
      (Y' := fun x => codeword (fun d => keep (x.1 d)) x.2.1 + keep x.2.2) keep onto (fun _ => 0)
      (fun x => by rw [add_zero, map_add, map_codeword]) (.const 0) (by affine)).of_eq rfl
  · rw [Law.mem_support_map] at drawn
    obtain ⟨F, hF, rfl⟩ := drawn
    exact ⟨(pad.short F hF).1, fun q => (pad.short F hF).2.map (keep · q) (fun _ _ => rfl) fun J hJ i => hJ _⟩

/-- **The ring** (Lemma 15.13). Independent pads on any list give a list that looks uniform and has a short relation. -/
theorem ring_of_pads (ciphers : SparseCiphers) (C : ℕ) :
    ∃ C' > 0, ∀ {E : Entries} {uniform}, IndependentPads (E.families (C + 3)) uniform C → HiddenRelations E C' := by
  obtain ⟨B, le, ciphers⟩ := ciphers (C + 2)
  refine ⟨10 * (B + 1), by omega, fun {E uniform} pads =>
    reduce pads ciphers (loss := fun s => 10 * (B * s)) (by at_most_linear) ?_⟩
  filter_upwards [eventually_large B] with s large ε δ δ' le le' ⟨pad⟩ cipher
  have := pad.nonempty
  have entries := pad.card_le
  have hundred := large.hundred.trans large.sublinear
  have pads := IndependentPad.padsOnOneList (V := E.V s) pad le (Bool × pad.Entry) (Fin (s * s))
    (by simp only [card_prod, card_fin, card_bool]; count_bits)
  have names : card (Fin (2 * segments s) × Str s × pad.Entry) ≤ 2 ^ ((C + 2) * s) := by
    have := Exponent.mono (Exponent.any _) large.segments_le
    simp only [card_prod, card_fin, show card (Str s) = 2 ^ s by simp]; count_bits
  replace cipher := (cipher _ _ (2 ^ cost C s) names (Exponent.mono entries size_le) (Exponent.mono le_rfl cost_le)).mono
    le_rfl le_rfl le'
  refine (pads.ring (.thereAndBack large.segments_pos) cipher (Nat.two_pow_pos _) (Exponent.mono entries size_le)
    (Nat.le_mul_of_pos_left s (by omega)) (large.segments_le.trans large.self_le) large.self_le (Exponent.mono le_rfl cost_le)
    large.hundred large.cheap).mono (Exponent.mono le_rfl (by linarith)) (Exponent.mono le_rfl ?_)
  linarith [segments_mul_cost_le 10 B s (by omega), Nat.zero_le (segments s * cost B s), Nat.zero_le (cost B s)]

/-- **The ring is a sharing** (Lemma 15.14), with a share for each position of its relation. The noise grows a little. -/
theorem HiddenRelations.sharings {A C : ℕ} {r : ℕ → ℕ} (h : HiddenRelations (matrices A r) C) (pos : 0 < C) :
    Sharings (matrices A fun s => r s + cost (3 * C) s) True (fun s => cost (3 * C) s + 1) (3 * C) := by
  obtain ⟨ε, small, h⟩ := h
  have hashing : Negl fun s => 1 / 2 ^ (s * s) :=
    .inv_two_pow fun c => (eventually_ge_atTop c).mono fun s => Nat.mul_le_mul_right s
  refine ⟨fun s => (2 ^ (C * s) + 1) * (2 * √(ε s + 4 * (1 / 2 ^ (s * s)))), by negligible, ?_⟩
  filter_upwards [h, eventually_large C] with s relation large
  have short := large.self_le
  have hundred := large.hundred
  have thrice : 3 * cost C s ≤ cost (3 * C) s := mul_cost_le 3
  obtain ⟨S⟩ := HiddenRelation.sharing (V := Square (A * s)) (t := cost (3 * C) s + 1) relation
    (splittable_lowRank _ (2 ^ (r s + cost (3 * C) s)))
    (fun J sum => (sum.size_le Matrix.rank Matrix.rank_zero Matrix.rank_add_le fun _ h => h).trans (by count_bits))
    (Nat.two_pow_pos _) (by count_bits)
  exact ⟨S.mono size_le (Nat.zero_le _) le_rfl⟩

/-! ## Fewer shares -/

/-- One reduction of the number of shares. -/
theorem Sharings.fewer {E : Entries} {uniform : Prop} {t t' : ℕ → ℕ} {C C' C'' : ℕ}
    (h : Sharings E uniform (fun s => t s + 1) C) (pads : SealedPads E C')
    (numbers : ∀ᶠ s in atTop, Reducible (segments s * s) (t s) (t' s) (cost C'' s)) :
    Sharings E uniform t' (32 * (C + C' + C'' + 1)) := by
  refine reduce h pads (loss := fun s => 70 * ((C + C' + C'' + 1) * s)) (by at_most_linear) ?_
  filter_upwards [eventually_large (C + C' + C'' + 1), numbers] with s large numbers ε δ δ' le le' ⟨S⟩ pads
  obtain ⟨S'⟩ := Sharing.fewerShares (S.mono size_le cost_le le) (E.splittable s)
    (fun Name _ names => (pads Name (Exponent.mono names large.sublinear)).mono size_le cost_le le') numbers cost_le
    large.hundred large.cheap
  exact ⟨S'.mono (by linarith) (mul_cost_le 32) le_rfl⟩

/-- **Fewer shares** (Lemma 15.15). Two reductions lead from the `2 ^ o(s)` shares of the ring to what the garbling can afford. -/
theorem fewer_shares (ciphers : SparseCiphers) (χ : ℕ) {C : ℕ} (pos : 0 < C) :
    ∃ C', ∀ {E uniform}, SparseMasks E χ → Sharings E uniform (fun s => cost C s + 1) C → Sharings E uniform gateInputs C' :=
  let ⟨_, sealed⟩ := sealing ciphers χ
  ⟨_, fun masks many => (many.fewer (sealed masks) (reducible_first C pos)).fewer (sealed masks) reducible_second⟩

end OneHardCode.Planting
