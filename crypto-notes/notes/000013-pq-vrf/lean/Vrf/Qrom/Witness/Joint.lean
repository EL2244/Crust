import Vrf.Qrom.Witness.Met
import Vrf.Qrom.Played
import Vrf.Qrom.Modes
import Vrf.Qrom.Levels
import Vrf.Qrom.Witness.Plant
/-! # Premises that hold together: played programs, lucky answers and the modes -/
noncomputable section
namespace Vrf.Qrom.Witness
open Classical Common Function Normal.Met
open Quantum
/-! ## Played programs -/
abbrev Bit {Q : Type} : Q → Type := fun _ => Bool
/-- A message (none), a counted oracle (inl) and a free one (inr). The player queries the first oracle, and then sends a message. -/
def sender : Attacker Unit (Option (ℕ ⊕ ℕ)) Bit Bool :=
  sweep (fun _ v => some (.inl v)) (fun _ u => if u then 1 else 0) fun _ b => .ask none fun r => .ret (r && b = 1)
def counted : Option (ℕ ⊕ ℕ) → Bool | some (.inl _) => true | _ => false
/-- Code that answers the counted oracle from two calls below, and a layer that answers it from one and a private oracle. -/
def doubling : Code Unit (Bit (Q := Option (ℕ ⊕ ℕ))) Bool Unit (Bit (Q := ℕ ⊕ ℕ)) Bool :=
  ⟨Unit, fun _ => pure ((), ()), fun c s => (·, s) <$> match c with
    | none => call (.inl 0)
    | some (.inl x) => .ask (.inl (2 * x)) fun u => .ask (.inl (2 * x + 1)) fun v => .ret (xor u v)
    | some (.inr x) => call (.inr x), fun a _ => xor a <$> call (.inl 1)⟩
def masking : Layer Unit (Bit (Q := Option (ℕ ⊕ ℕ))) Bool Unit (Bit (Q := ℕ ⊕ ℕ)) Bool :=
  ⟨Unit, ℕ, Bit, fun _ => unif Bool, fun _ => pure ((), ()), fun c s => (·, s) <$> match c with
    | none => .ask (.inl (.inl 0)) .ret
    | some (.inl x) => .ask (.inl (.inl x)) fun u => .ask (.inr x) fun v => .ret (xor u v)
    | some (.inr x) => .ask (.inl (.inr x)) .ret, fun a _ => .ask (.inl (.inl 1)) fun u => .ret (xor a u)⟩
theorem own {G α : Type} {RG : G → Type} {m : G → Bool} {h : (x : Option (ℕ ⊕ ℕ)) → Unit → Prog G RG (Bool × Unit)} {z} {f : RG z → Bool}
    (e : h none () = .ask z fun r => .ret (f r, ())) (mz : m z) {p : Prog _ Bit α} {n} (u : Law.Calls Option.isNone p n) :
    Law.Own Option.isSome m h p () n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun c hc => ih c (u c hc)
  | ask x k ih =>
    rcases x with _ | x
    · refine (if_neg nofun).mpr ?_
      rw [e]; exact ⟨by rw [mz]; exact u.1, fun r => by rw [mz]; exact ih _ (u.2 _)⟩
    · exact (if_pos rfl).mpr fun r => ih r (u.2 r)
theorem once : Law.Calls Option.isNone (sender.shadow ()) 1 := sweep_calls (fun _ => rfl) fun _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem sent : Played Option.isSome counted 1 1 1 0 sender.shadow :=
  have c : sender.Caps Option.isSome 1 1 1 0 := sweep_meets (fun _ _ => rfl) fun _ _ => ⟨le_rfl, fun _ => trivial⟩
  (playing.1 _ _ _ _ _ _ _ _ _ _).1 sender Option.isSome c (fun _ => id) (by rintro (_ | _ | _) h <;> first | rfl | cases h)
/-- The premises on code, and those on a layer, around the program p. -/
def Surrounds (p : Unit → Prog (Option (ℕ ⊕ ℕ)) Bit Bool) : Prop := let a := Option.isSome (α := ℕ ⊕ ℕ)
  let a₂ : (ℕ ⊕ ℕ) ⊕ ℕ → Bool := Sum.elim all all; let o₂ := Sum.elim Sum.isLeft fun _ : ℕ => false
  (∀ x s, a x → ∃ f, Reads all Sum.isLeft f (if counted x then 2 else 0) ∧ doubling.host x s = (·, s) <$> f) ∧
  (∀ i, Law.Spends Sum.isLeft (doubling.first i) 0 fun y _ => Law.Own a Sum.isLeft doubling.host (p y.1) y.2 1) ∧
  (∀ r s, Law.Calls Sum.isLeft (doubling.last r s) 1) ∧ (∀ y : ℕ ⊕ ℕ, all y → Finite (Bit y)) ∧
  (∀ x s, a x → ∃ f, Reads a₂ o₂ f (if counted x then 1 else 0) ∧ masking.host x s = (·, s) <$> f) ∧
  (∀ i, Law.Spends o₂ (masking.first i) 0 fun y _ => Law.Own a o₂ masking.host (p y.1) y.2 1) ∧ ∀ r s, Law.Calls o₂ (masking.last r s) 1
theorem surrounds {p} (u : Law.Calls Option.isNone (p ()) 1) : Surrounds p := by
  refine ⟨?_, fun _ => own (z := .inl 0) (f := id) rfl rfl u, fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => inferInstanceAs (Finite Bool), ?_,
    fun _ => own (z := .inl (.inl 0)) (f := id) rfl rfl u, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩ <;> rintro (_ | x | x) s h
  · cases h
  · exact ⟨.ask (.inl (2 * x)) fun u => .ask (.inl (2 * x + 1)) fun v => .ret (xor u v),
      ⟨rfl, one_le_two, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩, rfl⟩
  · exact ⟨call (.inr x), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · cases h
  · exact ⟨.ask (.inl (.inl x)) fun u => .ask (.inr x) fun v => .ret (xor u v), ⟨rfl, le_rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩, rfl⟩
  · exact ⟨.ask (.inl (.inr x)) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
/-- The premises on code and layers around a played program hold together, with a counted oracle, a free oracle and a message. -/
theorem surroundsMet : Played Option.isSome counted 1 1 1 0 sender.shadow ∧ Surrounds sender.shadow := ⟨sent, surrounds once⟩
/-- The premises on the planting for lucky answers hold on four points with 16 answers each, and a table with a lucky point exists. -/
theorem luckyMet : Fresh whole id update hay all ∧ (∀ w z v, needle (update w z v) z → all z) ∧ (∀ w z, needle w z → all z) ∧
    (∀ w z, mean (hay z) (fun v => ind (needle (update w z v) z)) ≤ .ofReal (1 / 16)) ∧ ∃ (g : Table Hay) (z : Fin 4), all z ∧ needle g z :=
  ⟨⟨fun _ _ _ _ => by simp only [id]; congr; exact Subsingleton.elim .., fun w z v _ => by simp,
      fun w z _ => by simp only [whole, id]; convert pi_fresh hay w z⟩, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun w z => by simp only [needle, update_self]; exact (share 0).le, fun _ => 0, 0, rfl, rfl⟩
/-- It queries the four points in superposition, reads the drawn value, and names a point. -/
def peeker : Attacker Unit (Fin 4 ⊕ Unit) (Two Hay fun _ => Fin 16) (Fin 4) :=
  sweep (fun _ v => .inl ⟨v % 4, Nat.mod_lt _ four_pos⟩) (fun | .inl _, u => if u = 0 then 1 else 0 | _, _ => 0) fun _ b =>
    .ask (.inr ()) fun w => .ret (if b = 1 ∧ w = 0 then 0 else 1)
/-- The premises on lucky answers beside a drawn table hold together, where the drawn value is the lucky answer. The bound is 9/16. -/
theorem besideMet : let mark : Fin 4 ⊕ Unit → Bool := Sum.elim all fun _ => false
    let check (y : Fin 4) : Prog (Fin 4 ⊕ Unit) (Two Hay fun _ => Fin 16) Prop := .ask (.inl y) fun u => .ask (.inr ()) fun v => .ret (u = v)
    let both (g : Table Hay) (w : Fin 16) : Table (Two Hay fun _ : Unit => Fin 16) := fun | .inl z => g z | .inr _ => w
    (∀ w, (0 : ℝ) ≤ 1 / 16 ∧ Rare hay all (fun g z => g z = w) (1 / 16)) ∧ mean (unif (Fin 16)) (fun _ => .ofReal (1 / 16)) ≤ .ofReal (1 / 16) ∧
    Counted all mark 1 1 1 0 (peeker.shadow ()) ∧ (∀ y, Law.Calls mark (check y) 1) ∧
    (∀ g w y, ∀ r ∈ (fixed (both g w) (logged (check y))).support, r.1 → ∃ z, .inl z ∈ r.2 ∧ g z = w) ∧
    Core.work (1 * 1) 1 (0 + 1) * (1 / 16) = 9 / 16 := by
  intro mark check both
  have c : peeker.Caps Sum.isLeft 1 1 1 0 := sweep_meets (fun _ _ => rfl) fun _ _ => ⟨le_rfl, fun _ => trivial⟩
  refine ⟨fun w => ⟨by norm_num, rare w⟩, (Common.mean_const ..).le, (counting.1 _ _ _ _ _ _ 1 1 1 0 c).1 () _ _ (fun _ _ => rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h), fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun g w y r hr u => ?_,
    by norm_num [Core.work]⟩
  cases (PMF.mem_support_pure_iff _ _).1 hr
  exact ⟨y, by simp, u⟩
end Vrf.Qrom.Witness

namespace Vrf.Qrom.Normal.Met
open Classical Vrf.Core Function Quantum.Hiding.Wit
open Common hiding right
section
variable {N : ℕ} {K : Type} (C Y : Type) [Fintype K] [Nonempty K] (x : Fin N) (e : Fin 64 → K) (y : Y) (X V : Type) [AddCommGroup V]
/-- Depth 2^64, one request, one-to-one codes of the answers in bit strings, and values that call the inner hash. -/
def Deep : Prop := let S := owner1 N K C; let A := seeker C Y x e y; let o := (hashed S Y id named).mark
  A.Caps o 1 1 (2 ^ 64) 1 ∧ Sends o A.shadow 1 ∧ (∀ v : V, v + v = 0) ∧
  (∃ enc : ∀ z, Above (S := S) id named (Y := Y) z → V, ∀ z, o z → Injective (enc z)) ∧ (hashedSeeds (N := N) (K := K) C X).Short 1
theorem deep_holds (two : ∀ v : V, v + v = 0) (f : C ↪ V) (g : Y ↪ V) : Deep C Y x e y X V := by
  refine ⟨⟨mass_flat, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, by norm_num, test_keeps mass_flat,
      fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    fun _ => sweep_calls (fun _ => rfl) fun _ _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, two,
    ⟨fun | .inl (.inl _), c => f c | .inl (.inr _), u => g u | .inr _, _ => 0, ?_⟩,
    (wrappers.2.1.2.2.2.2 _ _ _ _ _ _ _ _ 0).1 fun _ _ _ => trivial⟩
  rintro ((_ | _) | _ | _ | p) h
  exacts [f.injective, g.injective, (nomatch h), (nomatch h), p.elim]
end
set_option exponentiation.threshold 600 in
/-- The same premises hold at 2^256 inputs and seeds of 256 bits, and at depth 2^64 with answers coded in 512 bits. -/
theorem levelsMet : let K := Fin (2 ^ 256); let C := Fin (2 ^ 512); let e : Fin 64 → K := Fin.castLE (by norm_num)
    Outer (N := 2 ^ 256) C K 0 e (e 0) ∧ Bias (N := 2 ^ 256) C K 0 e (e 0) (fun _ => (0 : Fin (2 ^ 512))) ∧ Inner (N := 2 ^ 256) C 0 e K e ∧
    Named (N := 2 ^ 256) C K 0 e (e 0) K (e 0) ∧ Joined (2 ^ 256) K C K K ∧ Deep (N := 2 ^ 256) C K 0 e (e 0) K (Fin 512 → ZMod 2) := by
  intro K C e
  have c : Fintype.card (Fin 512 → ZMod 2) = 2 ^ 512 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  obtain ⟨f⟩ : Nonempty (C ↪ (Fin 512 → ZMod 2)) := Embedding.nonempty_of_card_le (by rw [c, Fintype.card_fin])
  obtain ⟨g⟩ : Nonempty (K ↪ (Fin 512 → ZMod 2)) :=
    Embedding.nonempty_of_card_le (by rw [c, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos (by norm_num))
  exact ⟨outer_holds _ _ _ _ _, bias_holds _ _ _ _ _ _, inner_holds _ _ _ _ _, named_holds _ _ _ _ _ _ _, joined_holds _ _ _ 0 e (e 0) (e 0),
    deep_holds _ _ _ _ _ _ _ (fun v => funext fun i => (by decide : ∀ u : ZMod 2, u + u = 0) (v i)) f g⟩
set_option exponentiation.threshold 600 in
/-- The premises of part (a) hold at values of 128 bits. -/
theorem narrowMet : let K := Fin (2 ^ 128); let e : Fin 64 → K := Fin.castLE (by norm_num)
    Outer (N := 2 ^ 256) (Fin (2 ^ 256)) K 0 e (e 0) := outer_holds _ _ _ _ _
section
variable {K X Seed In : Type} [Fintype K] [Fintype X] [AddCommGroup X] [Fintype Seed] [Nonempty K] [Nonempty Seed]
  (key : Seed → Bool → K) (b : K → X) (B : Finset In) (x : In) (e : Fin 64 → In)
/-- It queries the hash at 64 inputs in superposition and peeks outside B. -/
def prying (h : x ∉ B) : Quantum.Attacker (Seed × X × X) _ (Two (Calls K X Seed In) (cipher key b B).Reply) Prop :=
  sweep (fun pk v => .inl (.inr (pk, e v))) (fun | .inl (.inr _), u => if b u = 0 then 1 else 0 | _, _ => 0) fun _ c =>
    .ask (.inr (.peek ⟨x, h⟩)) fun y => .ret (c = 1 ∧ y = 0)
/-- Values and peeks take two calls, a peek exists, and a player makes one. -/
def Peeks : Prop := (∃ W : Valued (cipher key b B), W.Short 2) ∧ ∃ h : x ∉ B, ∀ i, Counted all all 1 1 1 1 ((prying key b B x e h).shadow i)
theorem peeks (h : x ∉ B) : Peeks key b B x e :=
  have c : (prying key b B x e h).Caps all 1 1 1 1 := sweep_meets (fun _ _ => rfl) fun _ _ => ⟨le_rfl, fun _ => trivial⟩
  ⟨⟨⟨(cipher key b B).output, fun _ _ _ _ _ => trivial, fun _ a => a.elim, fun _ _ _ => .inl rfl⟩,
      fun _ _ _ => ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩, fun _ _ _ => ⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩⟩,
    h, fun i => (counting.1 _ _ _ _ _ _ 1 1 1 1 c).1 i _ _ (fun _ => id) fun _ => id⟩
end
/-- The premises on the cipher instance hold at keys and blocks of 256 bits, with values and peeks that call both oracles. -/
theorem peeksMet : let K := Fin (2 ^ 256); let key (_ : Fin (2 ^ 128)) (t : Bool) : K := if t then (1 : Fin (2 ^ 256)) else (0 : Fin (2 ^ 256))
    (∀ s, key s false ≠ key s true) ∧ (Finset.range (2 ^ 64)).card ≤ 2 ^ 64 ∧
    Peeks (X := Fin (2 ^ 256)) key id (Finset.range (2 ^ 64)) (2 ^ 64) Fin.val :=
  ⟨fun _ h => by simpa using congrArg Fin.val h, (Finset.card_range _).le, peeks _ _ _ _ _ Finset.notMem_range_self⟩
end Vrf.Qrom.Normal.Met

namespace Vrf.Qrom.Modes.Met
open Classical Common Function Normal.Met
open Quantum (Attacker Same)
set_option exponentiation.threshold 512
/-! ## The modes -/
section
variable {K Ky Sd : Type} {M : K → Type} [∀ k, AddCommGroup (M k)] (Hv : Type) (k₀ : K) (e : Fin 64 → M k₀) (k : Ky)
/-- A test tells whether a user has a given key. -/
def keyTest : Option (Fin 2 → Ky) → Fin 2 × Ky → Bool | some s, x => s x.1 = x.2 | none, _ => false
/-- It queries the family at 64 blocks, asks for a public key and an evaluation in one batch, and tests a key. -/
def user (w : Fin 2 → Sd) : Attacker Unit (Ask M (Fin 2) (Fin 2 × Ky) (Sd ⊕ ℕ) Unit) (Ask.Reply Hv (fun _ => Bool) fun _ => Bool) Prop :=
  sweep (fun _ v => .fwd k₀ (e v)) (fun | .fwd .., b => if b = 0 then 1 else 0 | _, _ => 0) fun _ b =>
    .ask (.eval 2 ![(0, .inl (w 0)), (1, .inr 0)]) fun r => .ask (.test (0, k)) fun t => .ret (b = 1 ∧ r.isSome ∧ t)
variable (Sd) [Fintype Ky] [Nonempty Ky]
/-- The premises on homes, tests and players, for two users. -/
def Users (η : ℝ) : Prop := (∀ x, Core.mass (unif (Fin 2 → Ky)) {s | keyTest (some s) x ≠ keyTest none x} ≤ η) ∧
  (∀ w : Fin 2 → Sd, Counted Ask.oracle Ask.oracle 1 1 1 1 ((user Hv k₀ e k w).shadow ()) ∧ Law.Calls (!·.oracle) ((user Hv k₀ e k w).shadow ()) 1) ∧
  ∀ w : Fin 2 → Sd, ¬ Triple ((Sum.inl : Sd → Sd ⊕ ℕ) ∘ w) ∧ (user Hv k₀ e k w).Caps Ask.oracle 1 1 1 1 ∧
    Same ((user Hv k₀ e k w).shadow ()) ((user Hv k₀ e k w).shadow ())
theorem users : Users Sd Hv k₀ e k (1 / Fintype.card Ky) := by
  have c (w : Fin 2 → Sd) : (user Hv k₀ e k w).Caps Ask.oracle 1 1 1 1 :=
    sweep_meets (fun _ _ => rfl) fun _ _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  refine ⟨fun x => (set_le _ (le_trans (Set.encard_le_encard fun s h => ?_) (range_le fun a : Ky => update (fun _ => a) x.1 x.2))).trans (le_of_eq ?_),
    fun w => ⟨(counting.1 _ _ _ _ _ _ 1 1 1 1 (c w)).1 () _ _ (fun _ => id) fun _ => id, ?_⟩,
    fun w => ⟨fun ⟨u, i, _⟩ => absurd (Fintype.card_le_of_injective u i) (by simp), c w, .refl _⟩⟩
  · have h : s x.1 = x.2 := by simpa [keyTest] using h
    refine ⟨s x.1.rev, funext fun j => ?_⟩
    obtain ⟨i, a⟩ := x
    fin_cases i <;> fin_cases j <;> simp_all
  · have : (Fintype.card Ky : ℝ) ≠ 0 := by simp
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; field_simp
  · exact sweep_calls (fun _ => rfl) fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
end
section
variable (Ky A : Type) [Fintype Ky] [AddCommGroup Ky] [Fintype A] [AddCommGroup A] (e : Fin 64 → Ky)
/-- A permutation of pairs with the key in the first part, and a cipher with keys in A. -/
abbrev asconAt := ascon (M := fun _ : Unit => Ky × A) () (.inl Ky A) (.inl Ky A) (Prod.mk_left_injective 0) (Prod.mk_left_injective 0)
abbrev aesAt := aes (M := fun _ : A => Ky) (.refl A) fun _ => .refl Ky
def Sized : Prop := Fintype.card Ky = 2 ^ 128 ∧ Fintype.card A = 2 ^ 192 ∧ Fintype.card (Ky × A) = 2 ^ 320 ∧
  (asconAt Ky A).Apart (1 / 2 ^ 192) ∧ (asconAt Ky A).Close (1 / 2 ^ 192) ∧ (aesAt Ky A).Apart 0 ∧ (aesAt Ky A).Close (1 / 2 ^ 192) ∧
  Users (M := fun _ : Unit => Ky × A) Ky (Ky × A) () (fun v => (e v, 0)) (0 : Ky) (1 / 2 ^ 128) ∧
  Users (M := fun _ : A => Ky) Ky (A × Ky) 0 e (0 : Ky) (1 / 2 ^ 128) ∧
  Users (M := fun _ : Ky => Ky) Ky (Ky × Ky) 0 e (0 : Ky) (1 / 2 ^ 128)
theorem sized (a : Fintype.card Ky = 2 ^ 128) (b : Fintype.card A = 2 ^ 192) : Sized Ky A e := by
  have c : Fintype.card (Ky × A) = 2 ^ 320 := by rw [Fintype.card_prod, a, b, ← pow_add]
  have d : ((Fintype.card Ky : ℝ) / Fintype.card (Ky × A)) = 1 / 2 ^ 192 := by rw [a, c]; norm_num
  have d' : ((Fintype.card Ky : ℝ) / Fintype.card (A × Ky)) = 1 / 2 ^ 192 := by rw [Fintype.card_prod, a, b]; norm_num
  have u : (1 / Fintype.card Ky : ℝ) = 1 / 2 ^ 128 := by rw [a]; norm_num
  exact ⟨a, b, c, d ▸ ascon_apart _ _ _ _ _, d ▸ ascon_close _ _ _ _ _, aes_apart _ _, d' ▸ aes_close _ _, u ▸ users _ _ _ _ _, u ▸ users _ _ _ _ _,
    u ▸ users _ _ _ _ _⟩
end
/-- The premises on the modes hold together at keys of 128 bits, for two users, tests of a key and a player with one query in superposition. -/
theorem modesMet : Sized (Fin (2 ^ 128)) (Fin (2 ^ 192)) (Fin.castLE (by norm_num)) := sized _ _ _ (Fintype.card_fin _) (Fintype.card_fin _)
end Vrf.Qrom.Modes.Met
