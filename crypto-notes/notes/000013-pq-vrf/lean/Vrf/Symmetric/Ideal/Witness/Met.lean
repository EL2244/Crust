import Vrf.Symmetric.Ideal.Main
import Vrf.Symmetric.Ideal.Witness.Budgets
import Vrf.Symmetric.Proof.BytesLanes
/-! # The premises of the bounds hold together, for players with a quantum query -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Witness
open Common hiding right Block
open Classical Vrf.Core Qrom Function
open Vrf.Math (F2)
section
variable {Q α : Type} {R : Q → Type} {a o : Q → Bool} {c : Fin 2 → Q} {φ : ∀ i, R (c i) → F2} {f : Prop → Prog Q R α} {n : ℕ}
theorem counted_after (h : ∀ i, a (c i)) (hf : ∀ y, Law.Calls o (f y) n) : Counted a o 1 1 1 n (sums c φ >>= f) :=
  Nat.zero_add n ▸ ((sums_holds ..).1 h).bind hf
theorem calls_after (h : ∀ i, o (c i) = false) (hf : ∀ y, Law.Calls o (f y) n) : Law.Calls o (sums c φ >>= f) n :=
  Hop.calls_le (calls_sums h) hf (Nat.zero_add n).le
theorem work_small {q d h : ℝ} (hq : q * d ≤ 2 ^ 40) (hh : h ≤ 2 ^ 40) : work q d h ≤ 2 ^ 64 := by
  have e : √(2 ^ 40) = (2 ^ 20 : ℝ) := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  calc _ ≤ (√(2 ^ 40) + 2 * √(2 ^ 40) : ℝ) ^ 2 := by unfold work; gcongr
    _ ≤ _ := by rw [e]; norm_num
end
section
variable {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K) (φ : M.X → F2) (x : M.In) (g : K)
/-- One query on both directions of P, then a guess at the value at x, a request for it, and the offset g listed or not. -/
def lister : M.keyed.values.guessing.Player (List K) := fun _ => sums (fun i => .inl (.inr (i = 0, 0))) (fun _ => φ) >>= fun b =>
  .ask (.inr (.act (.inr (x, 0)))) fun _ => .ask (.inr (.output x)) fun _ => .ret (if b then [g] else [])
/-- The same query, then a request for the value at x and a test of the offset g. -/
def teller : M.keyed.tested.Player Prop := fun _ => sums (fun i => .inl (.inr (i = 0, 0))) (fun _ => φ) >>= fun b =>
  .ask (.inr (.output x)) fun _ => .ask (.inr (.peek g)) fun r => .ret (b ∧ r.isSome)
theorem lister_fits : Mode.Budget (lister M φ x g) 1 1 0 1 1 1 1 ∧ (∀ pk, Law.Calls Mode.guesses (lister M φ x g pk) 1) ∧
    ∀ pk, Leaves (·.length ≤ 1) (lister M φ x g pk) :=
  ⟨⟨fun _ => counted_after (fun _ => rfl) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => counted_after (fun _ => rfl) fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => calls_after (fun _ => rfl) fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun _ => calls_after (fun _ => rfl) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => Hop.leaves_bind (Hop.leaves_true _) fun b _ _ _ => show (if b then [g] else []).length ≤ 1 by split <;> simp⟩
theorem teller_fits : Mode.Budget (teller M φ x g) 1 1 1 1 1 1 1 :=
  ⟨fun _ => counted_after (fun _ => rfl) fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => counted_after (fun _ => rfl) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => calls_after (fun _ => rfl) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
end
open AsconVrf Vole
abbrev In32 := Bits (Fin 256)
theorem whole_ideal (P : Cipher.Params) : Whole (Cipher.ideal P) :=
  Proof.whole_beside (Proof.whole_random _) (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..))
theorem plain_shared (P : Cipher.Params) : ∀ z, NoDraw (shared P z) := Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)
/-- The Ascon mode beside the oracles of the crate, on inputs of 32 bytes, meets the premises of Listing and Telling with these players. -/
def ModeMeets : Prop := ∀ s : Coded.Size, let P := Coded.P s In32; let M := mode expand In32 (shared P)
  P.Ok ∧ M.Ok (law expand In32) ∧ Whole (Cipher.ideal P) ∧ M.Load 3 2 load ∧ M.Guess (1 / 2 ^ 128) ∧ let B := lister M bit 0 0
  Mode.Budget B 1 1 0 1 1 1 1 ∧ (∀ pk, Law.Calls Mode.guesses (B pk) 1) ∧ (∀ pk, Leaves (·.length ≤ 1) (B pk)) ∧
    Mode.Budget (teller M bit 0 0) 1 1 1 1 1 1 1
attribute [local irreducible] NoDraw in
theorem modeMeets : ModeMeets := fun s => by
  intro P M
  have l := loads (X := expand) (e := shared P) In32
  have b := lister_fits M bit (0 : In32) 0
  exact ⟨Coded.params_ok s _, mode_ok (X := expand) In32 (plain_shared P) plain_stream plain_stream, whole_ideal P, l.1, l.2, b.1, b.2.1, b.2.2,
    teller_fits M bit (0 : In32) 0⟩
section
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') {In : Type} (e : (z : Z') → Prog Z V (V' z)) (x : In)
/-- The two players in the games of the Ascon mode. -/
def asconLister : (keyedOn X In e).values.guessing.Player (List (Bits (Fin 128))) := lister (mode X In e) bit x 0
def asconTeller : (keyedOn X In e).tested.Player Prop := teller (mode X In e) bit x 0
theorem ascon_fits : (Budget (asconLister X e x) 1 1 0 1 1 1 1 ∧ (∀ pk, Law.Calls guesses (asconLister X e x pk) 1) ∧
    ∀ pk, Leaves (·.length ≤ 1) (asconLister X e x pk)) ∧ Budget (asconTeller X e x) 1 1 1 1 1 1 1 :=
  ⟨⟨⟨fun _ => counted_after (fun _ => rfl) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      fun _ => counted_after (fun _ => rfl) fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      fun _ => calls_after (fun _ => rfl) fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      fun _ => calls_after (fun _ => rfl) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, (lister_fits (mode X In e) bit x 0).2.2⟩,
    ⟨fun _ => counted_after (fun _ => rfl) fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      fun _ => counted_after (fun _ => rfl) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      fun _ => calls_after (fun _ => rfl) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
end
/-- They meet the premises of the bounds for the Ascon mode in the same world, at the work 2^64. -/
def AsconMeets : Prop := ∀ s : Coded.Size, let P := Coded.P s In32; let e := shared P
  let B := asconLister expand e (0 : In32); let q : ℕ := 1; let d : ℕ := 1; let h : ℕ := 1; let u : ℕ := 1; let n : ℕ := 1
  (∀ z, NoDraw (e z)) ∧ (∀ d, NoDraw (expand.x₁ d)) ∧ (∀ d, NoDraw (expand.x₂ d)) ∧ Whole (Cipher.ideal P) ∧
  ((Budget B 1 1 0 1 1 1 1 ∧ (∀ pk, Law.Calls guesses (B pk) 1) ∧ ∀ pk, Leaves (·.length ≤ 1) (B pk)) ∧
    Budget (asconTeller expand e (0 : In32)) q d h q d u n) ∧
  work q (max d (n + 1)) h ≤ 2 ^ 64 ∧ work q d (u + 2 : ℕ) ≤ 2 ^ 64 ∧ fat expand In32 e (Cipher.ideal P) ≤ 1 / 2 ^ 234
attribute [local irreducible] NoDraw Law.Calls in
theorem asconMeets : AsconMeets := fun s =>
  ⟨plain_shared _, plain_stream, plain_stream, whole_ideal _, ascon_fits expand (shared (Coded.P s In32)) (0 : In32),
    work_small (by norm_num) (by norm_num), work_small (by norm_num) (by norm_num), (Main.thin In32).2 (Coded.P s In32)⟩
/-- The 128-bit form with no key added at the end. -/
@[reducible] def open128 : Mode (Z := Math.Bits 128 ⊕ (Math.Bits 128 × Block) × In32) (fun _ => Block) (fun _ : Bool => Block) (Ascon.Key Math.F2) :=
  { short In32 fun _ : Bool => Block with
    out := 0, target := fun pk => pure fun _ => pk.2
    commit := fun s k => .ask (.inl (.inl (.inl s))) fun c : Block => .ask (.inr (true, c + putHom 1 k)) fun y : Block => .ret y }
/-- On a table and a permutation of each mode, some string r has the target that commit reaches. -/
def Reached {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K) : Prop :=
  ∃ g P s k r, val g (M.target (s, r)) k = (P : Equiv.Perm M.X) (val g (M.hash (M.seedAt s)) + M.inn k)
theorem reached {Z G K : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} {ν} (ok : M.Ok ν) {E : Env G RG} : Reached M :=
  let ⟨t, _⟩ := E.start.support_nonempty; let s := Classical.arbitrary M.S
  let g : (z : Z ⊕ G) → Two V RG z := fun | .inl z => (ν z).support_nonempty.some | .inr z => (E.answer z t).support_nonempty.some.1
  ⟨g, 1, s, 0, (ok.onto g s 0).2 _⟩
/-- That form meets Ok beside a random oracle, and the case of commit occurs in the 128-bit form and in both Ascon modes. -/
def Cases : Prop := (open128.Ok (fun _ => unif Block) ∧ Whole (Env.random fun _ : Bool => unif Block) ∧ open128.out = 0) ∧
  Reached (short In32 fun _ : Bool => Block) ∧ Reached (mode (V := fun _ : Bool => Block) direct In32 (·.elim)) ∧
  ∀ s, Reached (mode expand In32 (shared (Coded.P s In32)))
theorem cases : Cases :=
  let E := Env.random fun _ : Bool => unif Block; have ok := (Main.short In32 _ _ E).1
  ⟨⟨⟨ok.inn, ok.inputs, ok.seeds, ok.hashes, fun _ => ⟨trivial, trivial⟩, fun _ _ _ => bijective_id, fun _ _ _ _ _ h => congrArg PMF.pure h.symm⟩,
    Proof.whole_random _, rfl⟩, reached ok (E := E), reached (Main.meets ..).1 (E := E), fun s => reached (modeMeets s).2.1 (E := Cipher.ideal _)⟩
/-! The theorems apply to these players. -/
attribute [local irreducible] NoDraw Law.Calls in
example (s : Coded.Size) : True := by
  obtain ⟨-, ok, hE, l, g, a, b, c, d⟩ := modeMeets s
  obtain ⟨he, h₁, h₂, -, ⟨⟨a', b', c'⟩, d'⟩, w, w', f⟩ := asconMeets s
  have := Main.listing _ _ _ _ _ _ _ _ _ _ _ _ ok hE l g _ _ _ _ _ _ _ _ _ _ a b c
  have := Main.telling _ _ _ _ _ _ _ _ _ _ _ _ ok hE l g _ _ _ _ _ _ _ _ d
  have := Main.asconListing _ _ _ _ _ _ _ _ he h₁ h₂ hE _ _ _ _ _ _ _ _ _ _ a' b' c'
  have := Main.asconTelling _ _ _ _ _ _ _ _ he h₁ h₂ hE _ _ _ _ _ _ _ _ d'
  have := Main.asconTelling128 _ _ _ _ _ _ _ _ he h₁ h₂ hE _ _ _ _ _ _ _ _ _ d' (by norm_num) w w' (by norm_num) f
  have := Main.unmasked _ _ _ _ _ _ _ _ (0 : In32) cases.1.1 cases.1.2.1 cases.1.2.2
  trivial
end Vrf.Symmetric.Ideal.Witness
