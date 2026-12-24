import ConstantDepthEncryption.TreeScheme
import Shared.Complexity.PolyTime

/-!
# An ordinary computer climbs the tree in polynomial time (Section 4)

One Turing machine decrypts the tree scheme at every large size. Beside the public key and the ciphertext, it is given the
shape of the guess trees, which is public: their heights, and the path that each bit belongs to.

It climbs from the leaves to the root, a level at a time. Where the paper interpolates, it needs no arithmetic in the field,
because the guess tree already lists all the polynomials. A guess is right if all the claims below it are true, and a claim is
true if some guess below it is right.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Filter

/-! ## The algorithm

The guess tree has `V` paths. The address of a path lists its choices from the root down: the number of a guess, the number of a
point, the number of a guess, and so on. -/

namespace Climber

variable {V : ℕ} (height : ℕ) (address : Fin V → List ℕ) (pk : Fin V → Bool)

/-- Whether the guess of level `k` on the path `u` is right, given the truth values of the claims one level below. -/
def guessRight (k : ℕ) (below : Fin V → Bool) (u : Fin V) : Bool :=
  ∀ v, (address v).take (2 * k + 1) = (address u).take (2 * k + 1) → below v

/-- Whether the claim of level `k` on the path `u` is true, given the same. -/
def claimTrue (k : ℕ) (below : Fin V → Bool) (u : Fin V) : Bool :=
  ∃ v, (address v).take (2 * k) = (address u).take (2 * k) ∧ guessRight address k below v

/-- The truth values of the claims of level `k`, found by climbing up from those of the leaves, which are the public key. -/
def climbTo (k : ℕ) : Fin V → Bool := (List.range' k (height - k)).foldr (claimTrue address) pk

/-- Whether all the guesses on the path `u` are right. -/
def selected (u : Fin V) : Bool := ∀ k < height, guessRight address k (climbTo height address pk (k + 1)) u

/-- What Eve sees of one tree with `V` paths: its height, the addresses, the public key, and the ciphertexts of `m` executions. -/
abbrev Input : Type := Σ V m : ℕ, ℕ × (Fin V → List ℕ) × (Fin V → Bool) × (Fin m → Fin V → Bool)

/-- Once Eve knows the selected paths, she decrypts as Alice does. -/
def decryptShare : Input → Bool
  | ⟨_, _, height, address, pk, c⟩ => ∀ ρ, ∃ u, selected height address pk u ∧ c ρ u

/-- The plaintext is the XOR of the share in the clear and the shares under all the trees. -/
def plaintext (input : Bool × List Input) : Bool := input.1 ^^ (input.2.countP decryptShare % 2 = 1)

section
variable {α : Type} {e : α → Tree} {V height k : α → ℕ} {address : ∀ a, Fin (V a) → List ℕ} {below : ∀ a, Fin (V a) → Bool}
  (hV : PTime e V) (haddress : PTime e address) (hbelow : PTime e below)
include hV haddress hbelow

@[local ptime] private theorem ptime_claimTrue (hk : PTime e k) : PTime e fun a => claimTrue (address a) (k a) (below a) := by
  unfold claimTrue
  polytime

private theorem ptime_selected {u : ∀ a, Fin (V a)} (hheight : PTime e height) (hu : PTime e u) :
    PTime e fun a => selected (height a) (address a) (below a) (u a) := by
  unfold selected
  polytime

end

attribute [local ptime] ptime_selected in
theorem polyTime_decryptShare : PolyTime decryptShare := by polytime

theorem polyTime_plaintext : PolyTime plaintext := by polytime [polyTime_decryptShare]

end Climber

/-! ## True claims and right guesses -/

variable {F : Type} [Field F] {L : List (Level F)}

/-- The claim of level `k` on a path is true, if the path starts by claiming the value `a` for a root that has the value `a'`. -/
def ClaimTrue : (L : List (Level F)) → (a a' : F) → KeyTree L → (k : ℕ) → Path L → Prop
  | [], a, a', _, _, _ | _ :: _, a, a', _, 0, _ => a = a'
  | l :: L, a, a', (τ, T), k + 1, (h, x, u) => ClaimTrue L (l.child a h x) (l.child a' τ x) (T x) k u

/-- The guess of level `k` on the path is the polynomial of its node. -/
def GuessRight : (L : List (Level F)) → (a a' : F) → KeyTree L → (k : ℕ) → Path L → Prop
  | [], a, a', _, _, _ => a = a'
  | _ :: _, a, a', (τ, _), 0, (h, _, _) => a = a' ∧ h = τ
  | l :: L, a, a', (τ, T), k + 1, (h, x, u) => GuessRight L (l.child a h x) (l.child a' τ x) (T x) k u

theorem claimTrue_root {a a' : F} {T : KeyTree L} {u : Path L} : ClaimTrue L a a' T 0 u ↔ a = a' := by
  cases L <;> simp only [ClaimTrue]

theorem claimTrue_leaf {a a' : F} {T : KeyTree L} {u : Path L} :
    ClaimTrue L a a' T L.length u ↔ claimed L a u = leaves L a' T (leafOf L u) := by
  induction L generalizing a a' with
  | nil => rfl
  | cons l L ih => exact ih

theorem selects_iff_guessRight (a : F) {T : KeyTree L} {u : Path L} :
    Selects L T u ↔ ∀ k < L.length, GuessRight L a a T k u := by
  induction L generalizing a with
  | nil => simp [Selects]
  | cons l L ih =>
    obtain ⟨τ, T⟩ := T
    obtain ⟨h, x, u⟩ := u
    simp only [List.length_cons, Nat.forall_lt_succ_left, Selects, GuessRight, true_and, eq_comm (a := h)]
    exact and_congr_right fun right => right ▸ ih _

variable [Fintype F]

/-- We number the guesses and the points of each level in any fixed way. -/
def addressOf : (L : List (Level F)) → Path L → List ℕ
  | [], _ => []
  | l :: L, (h, x, u) => Finite.equivFin l.Mask h :: Finite.equivFin l.points x :: addressOf L u

/-- An address is a short list of small numbers. -/
theorem addressOf_short {m : ℕ} {β : ℝ} (fits : Fits L m β) (u : Path L) :
    (addressOf L u).length = 2 * L.length ∧ ∀ number ∈ addressOf L u, number < m := by
  induction L with
  | nil => simp [addressOf]
  | cons l L ih =>
    obtain ⟨h, x, u⟩ := u
    obtain ⟨length, small⟩ := ih fits.tail u
    simp only [addressOf, List.length_cons, List.forall_mem_cons]
    exact ⟨by omega, (Fin.is_lt _).trans_le fits.masks, (Fin.is_lt _).trans_le fits.root.Q_le, small⟩

private theorem take_addressOf_eq {l : Level F} {h h' : l.Mask} {x x' : l.points} {u u' : Path L} {j : ℕ} :
    (addressOf (l :: L) (h', x', u')).take (j + 2) = (addressOf (l :: L) (h, x, u)).take (j + 2) ↔
      h' = h ∧ x' = x ∧ (addressOf L u').take j = (addressOf L u).take j := by
  simp only [addressOf, List.take_succ_cons, List.cons.injEq, Fin.val_inj, Equiv.apply_eq_iff_eq]

/-- **A guess is right if all the claims below it are true,** because a wrong polynomial agrees with Alice's in few places. -/
theorem guessRight_iff (wide : ∀ l ∈ L, l.length ≤ Nat.card l.points) {a a' : F} {T : KeyTree L} {k : ℕ} {u : Path L} :
    GuessRight L a a' T k u ↔
      ∀ v, (addressOf L v).take (2 * k + 1) = (addressOf L u).take (2 * k + 1) → ClaimTrue L a a' T (k + 1) v := by
  induction L generalizing a a' k with
  | nil => simp [GuessRight, ClaimTrue, addressOf]
  | cons l L ih =>
    obtain ⟨τ, T⟩ := T
    obtain ⟨h, x, u⟩ := u
    obtain ⟨here, below⟩ := List.forall_mem_cons.1 wide
    rcases k with _ | k
    · simp only [Prod.forall, GuessRight, ClaimTrue, claimTrue_root, addressOf, Nat.mul_zero, List.take_succ_cons,
        List.take_zero, List.cons.injEq, Fin.val_inj, Equiv.apply_eq_iff_eq, and_true]
      refine ⟨by rintro ⟨rfl, rfl⟩ _ _ _ rfl; rfl, fun allTrue => ?_⟩
      exact l.eq_of_agree (S := .univ) (here.trans_eq Nat.card_eq_fintype_card) fun y _ => allTrue h y u rfl
    · simp only [Prod.forall, GuessRight, ClaimTrue, ih below, show 2 * (k + 1) + 1 = 2 * k + 1 + 2 from rfl, take_addressOf_eq]
      exact ⟨by rintro allTrue _ _ v ⟨rfl, rfl, same⟩; exact allTrue v same, fun allTrue v same => allTrue h x v ⟨rfl, rfl, same⟩⟩

/-- **A claim is true if some guess below it is right.** -/
theorem claimTrue_iff {a a' : F} {T : KeyTree L} {k : ℕ} {u : Path L} :
    ClaimTrue L a a' T k u ↔ ∃ v, (addressOf L v).take (2 * k) = (addressOf L u).take (2 * k) ∧ GuessRight L a a' T k v := by
  induction L generalizing a a' k with
  | nil => simp [GuessRight, ClaimTrue, addressOf]
  | cons l L ih =>
    obtain ⟨τ, T⟩ := T
    obtain ⟨h, x, u⟩ := u
    rcases k with _ | k
    · exact ⟨fun same => ⟨(τ, x, u), rfl, same, rfl⟩, fun ⟨(_, _, _), _, same, _⟩ => same⟩
    · simp only [Prod.exists, GuessRight, ClaimTrue, ih, Nat.mul_succ, take_addressOf_eq]
      refine ⟨fun ⟨v, same, right⟩ => ⟨h, x, v, ⟨rfl, rfl, same⟩, right⟩, ?_⟩
      rintro ⟨_, _, v, ⟨rfl, rfl, same⟩, right⟩
      exact ⟨v, same, right⟩

/-! ## The algorithm decrypts -/

/-- In whatever order the paths are listed, the algorithm finds those that Alice's tree selects. They are her secret key. -/
theorem Climber.selected_iff (wide : ∀ l ∈ L, l.length ≤ Nat.card l.points) {V : ℕ} (path : Fin V ≃ Path L) (T : KeyTree L)
    (u : Fin V) :
    selected L.length (fun v => addressOf L (path v)) (fun v => publicKey L 1 T (path v)) u = true ↔ Selects L T (path u) := by
  have guesses {k : ℕ} {below : Fin V → Bool} (known : ∀ v, below v = true ↔ ClaimTrue L 1 1 T (k + 1) (path v)) (u : Fin V) :
      guessRight (fun v => addressOf L (path v)) k below u = true ↔ GuessRight L 1 1 T k (path u) := by
    rw [guessRight_iff wide, path.surjective.forall]
    simp only [guessRight, decide_eq_true_eq, known]
  -- By induction from the leaves, the climb finds the truth values of every level.
  have claims (j k : ℕ) (sum : k + j = L.length) (u : Fin V) :
      (List.range' k j).foldr (claimTrue fun v => addressOf L (path v)) (fun v => publicKey L 1 T (path v)) u = true ↔
        ClaimTrue L 1 1 T k (path u) := by
    induction j generalizing k u with
    | zero => obtain rfl : k = L.length := sum; simp [claimTrue_leaf, publicKey, truthValues]
    | succ j ih =>
      rw [claimTrue_iff, path.surjective.exists, List.range'_succ, List.foldr_cons]
      simp only [claimTrue, decide_eq_true_eq, guesses (ih (k + 1) (by omega))]
  rw [selected, decide_eq_true_eq, selects_iff_guessRight 1]
  exact forall₂_congr fun k inner => guesses (claims _ _ (by omega)) u

/-- A public key and a ciphertext, written out path by path, with the address of each path. -/
def writeOut (L : List (Level F)) {m : ℕ} (pk : Path L → Bool) (c : Fin m → Path L → Bool) : Climber.Input :=
  let path := (Finite.equivFin (Path L)).symm
  ⟨Nat.card (Path L), m, L.length, fun u => addressOf L (path u), fun u => pk (path u), fun ρ u => c ρ (path u)⟩

theorem Climber.decryptShare_eq (wide : ∀ l ∈ L, l.length ≤ Nat.card l.points) {m : ℕ} {keys}
    (generated : keys ∈ (errorFreeScheme L m).gen.support) (c : Fin m → Path L → Bool) :
    (errorFreeScheme L m).dec keys.2 c = some (decryptShare (writeOut L keys.1 c)) := by
  obtain ⟨T, -, rfl⟩ := Law.mem_support_map.1 generated
  refine congrArg some (decide_eq_decide.2 (forall_congr' fun ρ => ?_))
  simp only [decrypt, decide_eq_true_eq, selected_iff wide]
  exact (Finite.equivFin (Path L)).symm.surjective.exists

/-! ## The input is short -/

/-- A bound on the length of a table with at most `m` entries, each of length at most `k`. -/
private def tableLength (m k : ℕ) : ℕ := m * (2 * m + k + 2) + 1

private theorem size_table_le {X : Type} [Coded X] {V m k : ℕ} {f : Fin V → X} (few : V ≤ m) (short : ∀ i, (enc (f i)).size ≤ k) :
    (enc f).size ≤ tableLength m k := by
  refine (size_enc_list_le (l := (allOf (Fin V)).map fun i => (⟨i, f i⟩ : Σ _, X)) (k := 2 * m + k + 1)
    (List.forall_mem_map.2 fun i _ => ?_)).trans (by unfold tableLength; gcongr; simpa using few)
  change (enc i.val).size + (enc (f i)).size + 1 ≤ _
  have := short i
  rw [size_enc_nat]
  omega

/-- A bound on the length of what Eve sees of one tree: three numbers, the addresses, the public key and the ciphertext. -/
private def inputLength (m : ℕ) : ℕ :=
  6 * m + 8 + tableLength m (m * (2 * m + 1) + 1) + tableLength m 3 + tableLength m (tableLength m 3)

private theorem size_writeOut_le {m : ℕ} {β : ℝ} (fits : Fits L m β) (pk : Path L → Bool) (c : Fin m → Path L → Bool) :
    (enc (writeOut L pk c)).size ≤ inputLength m := by
  let path := (Finite.equivFin (Path L)).symm
  have low := fits.height_le
  have paths := fits.paths
  have bits (string : Path L → Bool) : (enc fun u => string (path u)).size ≤ tableLength m 3 :=
    size_table_le paths fun u => by cases string (path u) <;> decide
  have addresses : (enc fun u => addressOf L (path u)).size ≤ tableLength m (m * (2 * m + 1) + 1) := by
    refine size_table_le paths fun u => ?_
    obtain ⟨length, small⟩ := addressOf_short fits (path u)
    refine (size_enc_list_le (k := 2 * m) fun number mem => ?_).trans (by gcongr; omega)
    have := small number mem
    rw [size_enc_nat]
    omega
  have key := bits pk
  have ciphertext := size_table_le le_rfl fun ρ => bits (c ρ)
  change (enc (Nat.card (Path L))).size + ((enc m).size + ((enc L.length).size + ((enc fun u => addressOf L (path u)).size +
    ((enc fun u => pk (path u)).size + (enc fun ρ u => c ρ (path u)).size + 1) + 1) + 1) + 1) + 1 ≤ _
  simp only [size_enc_nat, inputLength]
  omega

/-- All that the machine is given: the share in the clear, and what Eve sees of each tree. -/
def writeOutAll {ℓ : ℕ} (pk : ∀ p : smallPrimes ℓ, Path (levels p ℓ) → Bool)
    (c : Bool × ∀ p : smallPrimes ℓ, Fin (executions ℓ) → Path (levels p ℓ) → Bool) : Bool × List Climber.Input :=
  (c.1, Finset.univ.toList.map fun p : smallPrimes ℓ => writeOut (levels p ℓ) (pk p) (c.2 p))

/-- With the addresses, the input still has at most `2 ^ ℓ ≤ n` bits. So no padding buys the machine extra time. -/
theorem writeOutAll_short : ∀ᶠ ℓ in atTop, ∀ pk c, codeLength (writeOutAll (ℓ := ℓ) pk c) ≤ 2 ^ ℓ := by
  have room : ∀ᶠ ℓ in atTop, 3 + (arity ℓ * (inputLength (executions ℓ) + 1) + 1) + 1 ≤ 2 ^ ℓ := by growth
  filter_upwards [eventually_large, room] with ℓ large room pk c
  have share : (enc c.1).size ≤ 3 := by cases c.1 <;> decide
  have trees : (enc (writeOutAll pk c).2).size ≤ arity ℓ * (inputLength (executions ℓ) + 1) + 1 :=
    (size_enc_list_le (List.forall_mem_map.2 fun p _ => size_writeOut_le (large.fits p).1 (pk p) (c.2 p))).trans
      (by gcongr; simpa using card_smallPrimes_le ℓ)
  exact (codeLength_eq _).trans_le ((Nat.succ_le_succ (Nat.add_le_add share trees)).trans room)

/-! ## The attack -/

/-- **One Turing machine, in polynomial time and on at most `n` bits of input, decrypts every ciphertext of the tree scheme
exactly as Alice does.** -/
theorem treeScheme_broken_in_polynomial_time : PolyTime Climber.plaintext ∧
    ∀ᶠ ℓ in atTop, ∀ keys ∈ (treeScheme ℓ).gen.support, ∀ c,
      codeLength (writeOutAll keys.1 c) ≤ 2 ^ ℓ ∧ (treeScheme ℓ).dec keys.2 c = Climber.plaintext (writeOutAll keys.1 c) := by
  refine ⟨Climber.polyTime_plaintext, ?_⟩
  filter_upwards [eventually_large, writeOutAll_short] with ℓ large short keys generated c
  refine ⟨short _ _, ?_⟩
  have shares (p : smallPrimes ℓ) := Climber.decryptShare_eq (fun l mem => ((large.fits p).1.dealers l mem).lt_points.le)
    (mem_support_of_mem_combine generated p) (c.2 p)
  have count (z : smallPrimes ℓ → Bool) : parityOf z = decide (Finset.univ.toList.countP z % 2 = 1) := by
    have : Finset.univ.toList.countP z = Finset.card {p | z p} := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
      exact congrArg Finset.card (Finset.ext (by simp))
    simp only [parityOf, Nat.odd_iff, this]
  simp only [treeScheme, combine, shares, Option.some.injEq, Bool.decide_eq_true, count, Climber.plaintext, writeOutAll,
    List.countP_map, Function.comp_def]

end ConstantDepthEncryption
