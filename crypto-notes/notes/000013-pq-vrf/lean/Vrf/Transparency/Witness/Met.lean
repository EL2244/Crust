import Vrf.Transparency.Main.Hiding
import Vrf.Transparency.Main.Ideal
import Vrf.Math.Fiber
import Vrf.Transparency.Witness.Systems
import Vrf.Transparency.Witness.PinsBytes
import Vrf.Transparency.Witness.Changes
import Vrf.Transparency.Witness.NoSimulator
import Vrf.Transparency.Cipher.Witness.Pins
import Vrf.Transparency.Cipher.Main.Forms
import Vrf.Transparency.Cipher.Statement.Totals
import Vrf.Transparency.Quantum.Witness.Hashed
import Vrf.Transparency.Quantum.Witness.Primitive
/-! # The premises of the theorems on directories hold together, with proofs that hash -/
noncomputable section
namespace Vrf.Transparency.Met
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Math Transparency.Lists Nets Alternating

/-! ## Players -/
/-- One shard, filled up to `2^ν` rows by repeating the first row, since the directories prove full shards only. -/
def fill {α : Type} (ν : ℕ) (l : List α) : List α := l ++ (List.replicate (2 ^ ν - l.length) (l.take 1)).flatten
def shard {α : Type} (ν : ℕ) (l : List α) : List (List α) := [fill ν l]
theorem shard_mem {α : Type} (ν : ℕ) (l : List α) (a : α) : a ∈ l ↔ ∃ s ∈ shard ν l, a ∈ s := by
  simp only [shard, fill, List.mem_singleton, exists_eq_left, List.mem_append, List.mem_flatten, List.mem_replicate]
  exact ⟨.inl, fun h => h.elim id fun ⟨_, ⟨_, e⟩, m⟩ => List.mem_of_mem_take (e ▸ m)⟩
theorem shard_sub {α : Type} (ν : ℕ) : ∀ l : List α, ∀ s ∈ shard ν l, s ⊆ l := fun l s m a h => (shard_mem ν l a).2 ⟨s, m, h⟩
theorem shard_full {α : Type} (ν : ℕ) (a : α) : ∀ s ∈ shard ν [a], s.length = 2 ^ ν := by
  have := Nat.one_le_two_pow (n := ν)
  simp [shard, fill]; omega
theorem counted {Q α : Type} {R : Q → Type} {p : Prog Q R α} {a o h} (c : Law.Calls o p h) (q d) : Qrom.Counted a o 1 q d h p :=
  ((Qrom.counting.2.1 _ _ _ p a o).2 _ _ _ _ ((Qrom.counting.2.1 _ _ _ p a o).1 h c)).1 1 q d h zero_le_one (Nat.zero_le _) (Nat.zero_le _) le_rfl
section
variable {G U Y Key Pub Z P K : Type} {R : G → Type} {V : Z → Type} {L : Labelling R U Y Key Pub}
/-- Hash a point of the proofs, insert a name, look it up, rotate, and compare the label of a challenge with the first label. -/
def visitor (n : ℕ) (_Γ : System L.rel V P K) (z : Z) : Attacker R (Fin 3) U Y Key Pub V P (n + 2) := do
  let _ ← call (Call.pass (.inr z))
  let y : Option Y ← call (Call.insert 0)
  let _ ← call (Call.lookup [0])
  let _ ← call Call.rotate
  let y' : Option Y ← call (Call.challenge 1 2)
  pure (y = y')
theorem visitor_fits (n : ℕ) (Γ : System L.rel V P K) (z : Z) : (∀ b, (run (shard 18) b (visitor n Γ z)).Fits 1 2) ∧
    (∀ b, Law.Calls Post.onProve (run (shard 18) b (visitor n Γ z)) 2) ∧ ∀ q d, Post.Queries Sum.isRight q d 1 (visitor n Γ z) := by
  refine ⟨fun b => ⟨?_, ?_⟩, fun b => ?_, counted ?_⟩
  all_goals simp [run, visitor, shard, front, Post.onProve, Law.Calls, call, Prog.bind_eq, Prog.map_eq, Prog.bind, Prog.serve, pure]
end
section
open Anchored
variable {Key S F Sh Z P K : Type} [Field F] [AddCommGroup Sh] {V : Z → Type} {c : Cipher Key F Sh}
/-- Hash a point of the proofs, have one of two hidden names registered, and ask for the audit of its anchor. -/
def registrar (N : ℕ) (_Γ : System (c.rel (S := S)) V P K) (z : Z) : Anchored.Attacker ℕ Key S F Sh ℕ P Bool V N := do
  let _ ← call (Anchored.Call.pass (.inr z))
  let some a ← call (Anchored.Call.put true 1 2 default 0) | pure False
  let r ← call (Anchored.Call.audit [a.1])
  pure r.isSome
/-- The server with both names hidden from the start, and full shards. -/
abbrev desk (Γ : System (c.rel (S := S)) V P K) (z : Z) (b : Bool) :=
  Anchored.run c (·.2.2.t) (fun _ _ => true) (shard 18) (shard 18) 0 (fun _ => True) b (registrar 2 Γ z)
theorem registrar_fits (Γ : System (c.rel (S := S)) V P K) (z : Z) :
    (∀ b, Front.Fits (sealed c (desk Γ z b)) 1 1) ∧ (∀ b, Law.Calls (· matches .inr (_, true, true, _)) (desk Γ z b) 1) ∧
      (registrar 2 Γ z).Fits 1 0 ∧ Post.Orders (registrar 2 Γ z) 1 1 0 ∧ ∀ q d, Post.Asks Sum.isRight q d 1 (registrar 2 Γ z) := by
  refine ⟨fun b => ⟨?_, ?_⟩, fun b => ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, counted ?_⟩
  iterate 3 simp [Anchored.run, registrar, sealed, sealAt, points, firstPoint, server, Anchored.place, hashOf, back', Law.Calls, call,
    Prog.bind_eq, Prog.map_eq, Prog.bind, Prog.serve, Prog.via]
  all_goals refine ⟨by simp, fun _ => ⟨by simp, fun r => ?_⟩⟩; cases r
  all_goals first | trivial | exact ⟨by simp, fun _ => trivial⟩
theorem registrar_orders (N : ℕ) (Γ : System (c.rel (S := S)) V P K) (z : Z) :
    Post.Orders (registrar N Γ z) 1 1 0 ∧ ∀ q d, Post.Asks Sum.isRight q d 1 (registrar N Γ z) := by
  refine ⟨⟨?_, ?_, ?_⟩, counted ?_⟩
  all_goals refine ⟨by simp, fun _ => ⟨by simp, fun r => ?_⟩⟩; cases r
  all_goals first | trivial | exact ⟨by simp, fun _ => trivial⟩
variable {G N : Type} {R : G → Type}
/-- A server that hashes a point of the proofs, asks for the challenge of its rotation, and shows one proof. -/
def rotor (_Γ : System (c.rel (S := S)) V P K) (z : Z) (p : Pk S F) (x : Anchored.Says S F Sh × P) (r : N) :
    World (Others R S F ℕ Unit Bool) V (Rooted ℕ Key S F Sh ℕ Unit P N 1) := do
  let g (e : ℕ) : Anchored.Gen S F Sh ℕ Unit := ⟨p, e, [], id, 0, ()⟩
  let _ ← call (Sum.inr z)
  let _ ← call (Sum.inl (Sum.inr (closing (g 0) (g 1))))
  pure ⟨⟨![g 0, g 1], 1, [x], 0, 0, 1, 0, 1, .absent 0, .absent 0, false⟩, fun _ => r, p, p, [], []⟩
theorem rotor_fits (Γ : System (c.rel (S := S)) V P K) (z p x) (r : N) : let B := rotor (R := R) Γ z p x r
    Law.Calls Sum.isRight B 1 ∧ Law.Calls (· matches .inl (.inr _)) B 1 ∧ Leaves (·.proofs.length ≤ 1) B :=
  ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ _ => le_rfl⟩
end

/-! ## The directories at ref.py's sizes: 2^32 counters, lookups of three labels, shards of 2^18 rows -/
abbrev ascon := padded 8 9 106 (2 ^ 32) 2
abbrev aes := padded 14 10 109 (2 ^ 32) 2
abbrev Seed := Bits (Fin 127)
theorem exact (long : Bool) : (asconKeys ascon.G.K Seed long).Exact (ascon.dm + 1) := (asconExact _ _ _).1
abbrev rotating (long : Bool) := (asconRotation ascon.G.K Seed long).jobs (ν := 18) num 3
abbrev anchored (long : Bool) := anchoredJobs ascon.G.K Seed long (ν := 18) (ν' := 18) num num 3
abbrev useOf (long : Bool) (i) := ((rotating long i).live ascon).use (((rotating long i).live ascon).faithful (exact long)) (rotating long i).π

/-- The premises of Theorem 1 and of Hiding hold for each job of the Ascon directory. -/
theorem wrapper (long : Bool) (i) : Sized ascon ∧ Fit ascon (((rotating long i).live ascon).lists _) ∧ (useOf long i).Reads ∧
    (useOf long i).Nonzero ∧ 128 ≤ card (Task.Tail (asconKeys ascon.G.K Seed long) (rotating long i).κ (rotating long i).N) ∧ 0 < ascon.t := by
  have p := (paddedSized (2 ^ 32) 2).1
  refine ⟨p, Task.fit _ (exact long) p.two, Task.use_reads _ _ _, Task.use_nonzero _ _ _ (·.2), ?_, Nat.two_pos⟩
  rw [card_sum, card_prod]
  exact (string_long long).trans ((Nat.le_mul_of_pos_left _ card_pos).trans (Nat.le_add_right _ _))
/-- The premises of Theorem 2 hold for the Ascon directory, against a player that hashes, inserts, looks up, rotates and challenges. -/
theorem privacy (long : Bool) : let Γ := directory ascon (exact long) (rotating long); let r := 25 * 18 + 608
    ¬ Γ.once ∧ Γ.Lawful ascon.t (calls ascon r + 2 * ascon.z.counters) (calls ascon r) (calls ascon r) ∧
      Γ.Hides (directoryLaw ascon (exact long) (rotating long)) (fun q n => card (Option (Fin 4)) * zkErr ascon r q n) ∧
      (∀ w, id (Γ.secret w) = w) ∧ (labelling (S := Seed) (E (long := long))).Stray (2 ^ (128 + 8 * long.toNat) / 2 ^ 320) ∧
      (∀ l : List (F320 × F320), ∀ s ∈ shard 18 l, s ⊆ l) ∧ (∀ a : F320 × F320, ∀ s ∈ shard 18 [a], s.length = 2 ^ 18) ∧ ∀ b, (run (shard 18) b (visitor 0 Γ ⟨some none, .one (0 : Bits (Fin 256))⟩)).Fits 1 2 := by
  have r := (asconRounds ascon.G.K Seed long 18 0 3 num num).1
  obtain ⟨once, sec, law, -⟩ := serves ascon _ _ _ _ _ _ _ (exact long) _ _ _ (paddedSized _ _).1 r
  exact ⟨once, law, conceals ascon _ _ _ _ _ _ _ (exact long) _ _ _ (paddedSized _ _).1 r (string_long long) Nat.two_pos,
    fun w => congrFun sec w, key_share long ▸ (fresh_alternating ℕ Empty _ Seed F320 (fun _ => Unit) (E (long := long)) nofun).1,
    shard_sub _, shard_full _, (visitor_fits ..).1⟩
/-- The premises of Theorem 4 hold for the anchored directory, against a player that hashes, has a hidden name registered and audits. -/
theorem hidden (long : Bool) : let Γ := directory ascon (exact long) (anchored long); let r := 39 * max 18 18 + 1110
    let z : Σ o, (orIdle (fun i => (anchored long i).piece ascon (exact long)) o).Z := ⟨some (.inr false), .one (0 : Bits (Fin 256))⟩
    Anchored.Setting F320 (Fin 160 → ZMod 2) ∧ (unif F320).map (cipher long).cut = unif (KeyBit long → ZMod 2) ∧ ¬ Γ.once ∧
      Γ.Lawful ascon.t (calls ascon r + 2 * ascon.z.counters) (calls ascon r) (calls ascon r) ∧
      Γ.Hides (directoryLaw ascon (exact long) (anchored long)) (fun q n => card (Fin 4 ⊕ Bool) * zkErr ascon r q n) ∧
      (∀ w, id (Γ.secret w) = w) ∧ (∀ l : List (Anchored.AnchorRow F320), ∀ s ∈ shard 18 l, s ⊆ l) ∧
      (∀ l : List (Anchored.CarryRow F320 (Fin 160 → ZMod 2)), ∀ s ∈ shard 18 l, s ⊆ l) ∧ (∀ b, Front.Fits (Anchored.sealed (cipher long) (desk Γ z b)) 1 1) ∧
      (∀ b, Law.Calls (· matches .inr (_, true, true, _)) (desk Γ z b) 1) ∧ (registrar 2 Γ z).Fits 1 0 := by
  have r := (asconRounds ascon.G.K Seed long 18 18 3 num num).2
  obtain ⟨once, sec, law, -⟩ := serves ascon _ _ _ _ _ _ _ (exact long) _ _ _ (paddedSized _ _).1 r
  obtain ⟨a, b, c, -⟩ := registrar_fits (directory ascon (exact long) (anchored long)) ⟨some (.inr false), .one (0 : Bits (Fin 256))⟩
  exact ⟨setting, cut_unif long, once, law, conceals ascon _ _ _ _ _ _ _ (exact long) _ _ _ (paddedSized _ _).1 r (string_long long) Nat.two_pos,
    fun w => congrFun sec w, shard_sub _, shard_sub _, a, fun x => by convert b x using 2 with x; rcases x with _ | ⟨_, _ | _, _ | _, _⟩ <;> rfl, c⟩

/-! ## Theorem 3 -/
/-- Proofs that send the witness with its hash. -/
def tagged {S W : Type} (rel : S → W → Prop) : System rel (fun _ : W => Bool) (W × Bool) Unit where
  prove _ w := (fun v => some (w, v)) <$> call w
  verify s π := (fun v => decide (rel s π.1 ∧ v = π.2)) <$> call π.1
  once := False
  σ := Unit
  start := ()
  set _ _ := none
  simulate _ u := pure (none, u)
  secret _ := ()
  guess _ _ := []
  extract _ _ π := some π.1
theorem short_ker : Nat.card (cipher false).short.ker = 2 ^ 160 := by
  have s : Function.Surjective (cipher false).short := fun k => ⟨F320.lanes.symm fun i j => if h : 64 * i.val + j.val < 160 then k ⟨_, h⟩ else 0, funext fun i => by
    have e : 64 * (i.val / 64 % 5) + i.val % 64 = i := by omega
    simp only [cipher, AddMonoidHom.mk'_apply, LinearEquiv.apply_symm_apply, first, Fin.val_ofNat, ZMod.val_natCast, e, i.2, dif_pos]⟩
  have := AddSubgroup.card_mul_index (cipher false).short.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 s, AddSubgroup.card_top, Nat.card_eq_fintype_card (α := F320), F320.card,
    Nat.card_eq_fintype_card (α := _ → _), card_fun, ZMod.card, card_fin, show 320 = 160 + 160 from rfl, pow_add] at this
  exact Nat.eq_of_mul_eq_mul_right (by positivity) this
/-- An entry's key is two words of the state. -/
def words (x : F320) : Ascon.Key (ZMod 2) := (F320.lanes.symm.toAddEquiv.symm x 1, F320.lanes.symm.toAddEquiv.symm x 2)
/-- Ascon's mode with 128-bit keys, on the permutation `π`. -/
abbrev mode (π : Equiv.Perm F320) := Ideal.cipher (F320.lanes.symm.toAddEquiv.toAddMonoidHom.comp Ideal.inShort)
  (F320.lanes.symm.toAddEquiv.toAddMonoidHom.comp Ideal.outShort) words (cipher false).short π
/-- The tree on the 320 bits of a label, with a hash into the numbers that has no collision. -/
def bitTree (Pk D : Type) : Merkle.Tree Pk F320 D ℕ :=
  ⟨fun x => epsilon (fun f : Merkle.Point Pk F320 D ℕ → ℕ => f.Injective) x + 1, 0,
    (Finset.univ (α := Bit)).toList.map fun b y => F320.lanes y b.1 b.2 = 1⟩
theorem bitTree_apart (Pk D : Type) : (bitTree Pk D).Apart := fun y y' e => F320.lanes.injective (funext₂ fun i j => by
  have := e _ (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ (i, j))))
  revert this; generalize F320.lanes y i j = a; generalize F320.lanes y' i j = b; revert a b; decide)
theorem bitTree_free (Pk D : Type) [Countable Pk] [Countable D] (b) : ¬ (bitTree Pk D).Holds b := by
  have : Countable (Merkle.Point Pk F320 D ℕ) := Function.Surjective.countable
    (f := fun x : D ⊕ F320 × ℕ ⊕ ℕ × ℕ ⊕ Pk × ℕ => match x with
      | .inl d => .wrap d | .inr (.inl a) => .leaf a.1 a.2 | .inr (.inr (.inl a)) => .node a.1 a.2 | .inr (.inr (.inr a)) => .root a.1 a.2) fun
    | .wrap d => ⟨.inl d, rfl⟩ | .leaf a b => ⟨.inr (.inl (a, b)), rfl⟩ | .node a b => ⟨.inr (.inr (.inl (a, b))), rfl⟩
    | .root a b => ⟨.inr (.inr (.inr (a, b))), rfl⟩
  have i := epsilon_spec (exists_injective_nat (Merkle.Point Pk F320 D ℕ))
  cases b with
  | clash a b => exact fun h => h.1 (i (Nat.succ_injective h.2))
  | zero a => exact Nat.succ_ne_zero _
theorem pk_countable : Countable (Anchored.Pk Seed F320) := Function.Surjective.countable
  (f := fun x : Bool × Seed × F320 => ⟨x.1, x.2.1, x.2.2⟩) fun x => ⟨(x.1, x.2, x.3), rfl⟩
theorem pub_countable : Countable (Pub Seed F320) := Function.Surjective.countable
  (f := fun x : Bool × Seed × F320 × F320 × F320ˣ × F320 => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩)
  fun x => ⟨(x.1, x.2, x.3, x.4, x.5, x.6), rfl⟩
/-- Some permutation of 320 bits in Ascon's mode meets both assumptions at the page's values. -/
theorem ideal : ∃ π, (mode π).Sums (2 ^ 40) (1 / 2 ^ 159) ∧ (mode π).Few 4 := by
  have z := (ascon_sized.1 F320 F320.lanes.symm.toAddEquiv).1
  have a := (ideal_few F320 _ _ _ _ words (cipher false).short z.inj).2.1 z
  have b := (ideal_sums F320 _ _ (F320.lanes.symm.toAddEquiv.toAddMonoidHom.comp Ideal.inShort)
    (F320.lanes.symm.toAddEquiv.toAddMonoidHom.comp Ideal.outShort) words (cipher false).short).2 F320.card short_ker
  by_contra n
  have u := add_le_add (b.trans (one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (by positivity)))) a
  refine absurd ((Core.mass_union' ..).trans u) (not_le.2 (lt_of_lt_of_eq (b := 1) (by
    have : (1 : ℝ) / 2 ^ 326 ≤ 1 / 4 := one_div_le_one_div_of_le four_pos ((by norm_num : (4 : ℝ) = 2 ^ 2) ▸ pow_le_pow_right₀ one_le_two (by decide))
    linarith) (Eq.symm ?_)))
  rw [Set.eq_univ_of_forall (s := _ ∪ _) fun P => by by_contra m; exact n ⟨_, not_not.1 fun x => m (.inl x), not_not.1 fun x => m (.inr x)⟩]
  rw [Core.mass, (PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _), ENNReal.toReal_one]
/-- The premises of Theorem 3 hold at the page's values, with paths, for proofs that send the witness with its hash and a server that
asks for a challenge. -/
theorem history : ∃ π, let c := mode π; let T := bitTree (Anchored.Pk Seed F320) F320; let Γ := tagged (c.rel (S := Seed))
    let B := rotor (R := fun _ : Unit => Bool) Γ 0 ⟨false, 0, 0⟩ (.direct ⟨false, 0, 0, 0, 1, 0⟩ [], 0, true) (0 : ℕ)
    Anchored.Setting F320 (Fin 160 → ZMod 2) ∧ T.Apart ∧ (∀ b, ¬ T.Holds b) ∧ (∀ z, Γ.set Γ.start z = none) ∧ (∀ s π, NoDraw (Γ.verify s π)) ∧
      (0 : ℝ) ≤ 1 / 2 ^ 159 ∧ c.Sums (2 ^ 40) (1 / 2 ^ 159) ∧ c.Few 4 ∧ Law.Calls Sum.isRight B 1 ∧
      Law.Calls (· matches .inl (.inr _)) B 1 ∧ Leaves (·.proofs.length ≤ 1) B :=
  let ⟨π, s, f⟩ := ideal; have := pk_countable
  ⟨π, setting, bitTree_apart _ _, bitTree_free _ _, fun _ => rfl, fun _ _ _ => trivial, by positivity, s, f, rotor_fits ..⟩

/-! ## Rows and marks -/
/-- A row passes the anchor check of the Ascon directory, and an anchor of the small directory is marked. -/
theorem rows (long : Bool) : (∃ (p : Pub Seed F320) (k : KeyBit long → ZMod 2) (a : Anchored.AnchorRow F320),
      (cipher long).opens p k ∧ (cipher long).anchorOk p k a) ∧
    ∃ a ∈ Anchored.Changed.Small.new.carried, Anchored.Changed.Small.ρ.Marked a.2 := by
  let C := cipher long
  refine ⟨⟨⟨false, 0, C.E 0 1, 1, 1, 0⟩, 0, ⟨C.E 0 ((1 : F320ˣ) * (1 + C.E (C.r 0 0) 1) + 0), C.E (C.r 0 0) 0, 1, 0, 0, 1⟩, rfl, ?_⟩,
    by decide +kernel⟩
  unfold Anchored.Cipher.anchorOk; exact ⟨by simp only [C], by simp only [C]⟩

/-! ## Against quantum queries, with digests -/
section
open Post
abbrev covered := asconSet (2 ^ 32) 256
theorem exact' (long : Bool) : (asconKeys covered.G.K Seed long).Exact (covered.dm + 1) := (asconExact _ _ _).1
abbrev rotating' (long : Bool) := (asconRotation covered.G.K Seed long).jobs (ν := 18) num 3
abbrev anchored' (long : Bool) := anchoredJobs covered.G.K Seed long (ν := 18) (ν' := 18) num num 3
/-- Three names, each a block with one bit set. The reserved blocks are all zeros and all ones. -/
def padding : Block.Padding (Fin 3) Block :=
  ⟨fun x y => if y = (0, x.castLE (by decide)) then 1 else 0, 0, 1, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem finite (long : Bool) : (∀ i, Finite (rotating' long i).A.St) ∧ ∀ i, Finite (anchored' long i).A.St :=
  let f := jobsFinite covered.G.K Seed _ long padding 18 18 3 num num; ⟨f.1, f.2.2⟩
theorem good' {Key Pub U Y S I : Type} [Fintype I] {C : Keys covered.G.K Key Pub U Y} {rel : S → Key × Key → Prop} {J : I → Job C rel} (e) (r : ℕ)
    (hJ : ∀ i, Finite (J i).A.St ∧ (J i).z.steps.length ≤ r) : let Ψ := (Form.digests : Form covered J).suite e r
    Post.Sound Ψ.Γ Ψ.E₀ Ψ.sound ∧ Post.Hides Ψ.Γ Ψ.T Ψ.E₀ Ψ.keep Ψ.hide ∧ (∀ s π, NoDraw (Ψ.Γ.verify s π)) ∧ Core.Whole Ψ.E₀ :=
  good hashedDigests hashedRunning cipherTrees coveredAt 8 9 106 _ _ (coveredAt _ 1 256 le_rfl).1 le_rfl (by decide) e r hJ _
/-- The premises of Theorem 2 from hiding hold for the Ascon directory at its own errors, and for the same player. -/
theorem quantumPrivacy (long : Bool) :
    let Ψ := (Form.digests : Form covered (rotating' long)).suite (exact' long) (25 * 18 + 608)
    let A := visitor 0 Ψ.Γ ⟨some none, .one (0 : Bits (Fin 256))⟩
    Post.Hides Ψ.Γ Ψ.T Ψ.E₀ Ψ.keep Ψ.hide ∧ Post.Sound Ψ.Γ Ψ.E₀ Ψ.sound ∧ (∀ s π, NoDraw (Ψ.Γ.verify s π)) ∧ Core.Whole Ψ.E₀ ∧
      Steady (Env.random (keyLaw (S := Seed) (F := F320))) ∧
      Steady (Post.world (X := Fin 3) (.random (keyLaw (S := Seed) (F := F320))) (fun _ => unif F320) Ψ.E₀) ∧
      (∀ l : List (F320 × F320), ∀ s ∈ shard 18 l, s ⊆ l) ∧
      Queries Sum.isRight (2 ^ 64) (2 ^ 40) 1 A ∧ ∀ b, Law.Calls onProve (run (shard 18) b A) 2 := by
  obtain ⟨s, h, l, w⟩ := good' (J := rotating' long) (exact' long) _ fun i => ⟨(finite long).1 i, (asconRounds _ Seed long 18 18 3 num num).1 i⟩
  exact ⟨h, s, l, w, steady_of_whole (Core.Proof.whole_random _), steady_of_whole
    (Core.Proof.whole_beside (Core.Proof.whole_beside (Core.Proof.whole_random _) (Core.Proof.whole_random _)) w), shard_sub _,
    (visitor_fits ..).2.2 _ _, (visitor_fits ..).2.1⟩
/-- The premises of Theorems 3 and 4 from soundness and hiding hold for the anchored directory at its own errors, but for the
assumption on sums. -/
theorem quantumHidden (long : Bool) :
    let Ψ := (Form.digests : Form covered (anchored' long)).suite (exact' long) (39 * max 18 18 + 1110)
    let z : Ψ.Z := ⟨some (.inr false), .one (0 : Bits (Fin 256))⟩
    let A := registrar 2 Ψ.Γ z
    Anchored.Setting F320 (Fin 160 → ZMod 2) ∧ (unif F320).map (cipher long).cut = unif (KeyBit long → ZMod 2) ∧
      Post.Hides Ψ.Γ Ψ.T Ψ.E₀ Ψ.keep Ψ.hide ∧ Post.Sound Ψ.Γ Ψ.E₀ Ψ.sound ∧ (∀ s π, NoDraw (Ψ.Γ.verify s π)) ∧ Core.Whole Ψ.E₀ ∧
      (∀ l : List (Anchored.AnchorRow F320), (∀ s ∈ shard 18 l, s ⊆ l) ∧ (shard 18 l).length ≤ 1) ∧
      (∀ l : List (Anchored.CarryRow F320 (Fin 160 → ZMod 2)), (∀ s ∈ shard 18 l, s ⊆ l) ∧ (shard 18 l).length ≤ 1) ∧ Orders A 1 1 0 ∧
      Asks Sum.isRight (2 ^ 64) (2 ^ 40) 1 A ∧ (bitTree (Anchored.Pk Seed F320) F320).Apart ∧
      ∃ p x, let B := rotor (R := fun _ : Unit => Bool) Ψ.Γ z p x (0 : ℕ)
        Qrom.Counted Qrom.all Sum.isRight 1 (2 ^ 64) (2 ^ 40) 1 B ∧ Qrom.Counted Qrom.all (· matches .inl (.inr _)) 1 (2 ^ 64) (2 ^ 40) 1 B := by
  obtain ⟨s, h, l, w⟩ := good' (J := anchored' long) (exact' long) _ fun i => ⟨(finite long).2 i, (asconRounds _ Seed long 18 18 3 num num).2 i⟩
  obtain ⟨π⟩ := proofs (J := anchored' long) ⟨0, Nat.two_pow_pos 32⟩ (.inr false) (exact' long) (39 * max 18 18 + 1110) .digests
  exact ⟨setting, cut_unif long, h, s, l, w, fun l => ⟨shard_sub _ l, le_rfl⟩, fun l => ⟨shard_sub _ l, le_rfl⟩, (registrar_fits ..).2.2.2.1,
    (registrar_fits ..).2.2.2.2 _ _, bitTree_apart _ _, ⟨false, 0, 0⟩, (.direct ⟨false, 0, 0, 0, 1, 0⟩ [], π), counted (rotor_fits ..).1 _ _,
    counted (by exact ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _ _⟩
end

/-! ## The AES directory -/
theorem exactAes : (Aes.keys aes.G.K Seed padding).Exact (aes.dm + 1) := Aes.exact ..
abbrev blocks := (aesRotate aes.G.K Seed padding).jobs (ν := 18) num 3
/-- The premises of Theorem 2 hold for the AES directory and the same player. -/
theorem aesPrivacy : let Γ := directory aes exactAes blocks; let r := 41 * 18 + 648
    ¬ Γ.once ∧ Γ.Lawful aes.t (calls aes r + 2 * aes.z.counters) (calls aes r) (calls aes r) ∧
      Γ.Hides (directoryLaw aes exactAes blocks) (fun q n => card (Option (Fin 4)) * zkErr aes r q n) ∧ (∀ w, id (Γ.secret w) = w) ∧
      (Block.labelling (S := Seed) aesPerm padding).Stray (card (BitVec 128) / (card Block * (card Block - 1))) ∧
      (∀ l : List (Block × Block), ∀ s ∈ shard 18 l, s ⊆ l) ∧ ∀ b, (run (shard 18) b (visitor 0 Γ ⟨some none, .one (0 : Bits (Fin 256))⟩)).Fits 1 2 := by
  have r := aesRounds aes.G.K Seed padding 18 3 num
  obtain ⟨once, sec, law, -⟩ := serves aes _ _ _ _ _ _ _ exactAes _ _ _ (paddedSized _ _).2.1 r
  exact ⟨once, law, conceals aes _ _ _ _ _ _ _ exactAes _ _ _ (paddedSized _ _).2.1 r (show 128 ≤ card Aes.Str by simp) Nat.two_pos,
    fun w => congrFun sec w, (fresh_block _ Empty _ Seed Block (fun _ => Unit) aesPerm padding (.fixed fun _ => 0) nofun).1, shard_sub _, (visitor_fits ..).1⟩

/-! ## Layouts, kept proofs, budgets and events -/
section
open Post
/-- A rotation of the Ascon directory has a true statement, and the simulator's record of a proof has a member. -/
theorem kept (long : Bool) : (∃ (U : (((rotating long none).live ascon).lists _).Use _) (s : _) (w : _), U.rel s w ∧ U = useOf long none) ∧
    Nonempty ((wrap ascon (((rotating long none).live ascon).lists _)).ops.Kept (wrap ascon (((rotating long none).live ascon).lists _)).faker) := by
  obtain ⟨h, e⟩ := (asconExact ascon.G.K Seed long).2
  let p (b : Bool) : Pub Seed F320 := ⟨b, 0, E (long := long) 0 (h + 1), h + 1, 1, 0⟩
  have live : ∀ b k, (asconKeys ascon.G.K Seed long).fill (p b) k ≠ 0 := fun b k z => by simpa [p] using e _ _ z
  let s : ((rotating long none).live ascon).St := ⟨⟨((p false, p true), fun _ => (label (E (long := long)) ⟨false, 0, 1, 0⟩ 1,
    label (E (long := long)) ⟨true, 0, 1, 0⟩ 1)), 0, rfl, rfl⟩, fun b => by cases b <;> exact live _⟩
  refine ⟨⟨useOf long none, s, _, ((rotating long none).iff s.1 (0, 0)).2 ⟨rfl, rfl, ⟨0, rfl, rfl⟩, List.forall_mem_ofFn_iff.2 fun _ => ⟨1, rfl, rfl⟩⟩, rfl⟩, ?_⟩
  let F := wrap ascon (((rotating long none).live ascon).lists _)
  let z : Bits (Fin 128) := 0
  let c : F.S.Chal := Classical.arbitrary _
  exact ⟨⟨(s, Lists.blank _), z, z, F.faker.plan.support_nonempty.some, ⟨0, Nat.two_pow_pos 32⟩, c, (F.faker.opening c).support_nonempty.some,
    Classical.arbitrary _, Classical.arbitrary _, Vole.val (fun x => (Pt.law x).support_nonempty.some)
      (F.ops.look (s, Lists.blank _) z c (fun _ _ => z) (Classical.arbitrary _))⟩⟩
/-- A rotation of the Ascon directory has a layout of 256 blocks of AES, and all its oracles have answers. -/
theorem layout (long : Bool) : ∃ (_ : Fintype (((rotating' long none).live covered).lists _).St)
    (_ : Nonempty (((rotating' long none).live covered).lists _).St)
    (Y : Layout (aesBlocks 8 9 106 (2 ^ 32) 1 256) (((rotating' long none).live covered).lists _)), Y.b + 2 = 256 ∧
      Nonempty (Y.Ans (.inl (((0 : Bits (Fin 128)), ()), true, (0 : Bits (Fin 128))))) ∧ Nonempty ((c : _) → Y.Ans c) := by
  obtain ⟨a, e⟩ := (laidOut Seed _ long padding (2 ^ 32) 1 256 18 18 3 num num (Nat.two_pow_pos 32) (by decide) (by decide) (by decide)).2.1 none
  exact ⟨a.fin, a.ne, a.Y, e, ⟨(0 : Bits (Fin 128))⟩, ⟨fun | .inl _ => (0 : Bits (Fin 128)) | .inr x => (Pt.law x).support_nonempty.some⟩⟩
theorem visitor_spends {G U Y Key Pub Z P K : Type} {R : G → Type} {V : Z → Type} {L : Labelling R U Y Key Pub} (n) (Γ : System L.rel V P K)
    (z : Z) (q d) : Spends (shard 18) (visitor n Γ z) q d 1 1 1 4 2 := by
  refine ⟨counted ?_ _ _, ?_, ?_, fun b => ?_, (visitor_fits n Γ z).2.1⟩
  all_goals simp [run, visitor, shard, front, onLabel, Qrom.all, Law.Calls, call, Prog.bind_eq, Prog.map_eq, Prog.bind, Prog.serve, pure]
/-- The premises of Theorem 2 for an ideal permutation hold at Ascon's maps, for fixed proofs and the player above in twelve generations, which calls the permutation. -/
theorem idealPrivacy (keep : Bool) : let e := F320.lanes.symm.toAddEquiv.toAddMonoidHom
    let L P := labelling (S := Seed) (Ideal.keyed (e.comp Ideal.inShort) (e.comp Ideal.outShort) P)
    let E₀ := Env.random fun _ : ℕ => unif Bool
    Ideal.Sized 128 (e.comp Ideal.inShort) (e.comp Ideal.outShort) ∧ Core.Whole E₀ ∧
      (∀ P, Post.Hides (Toy.mute (L P).rel fun _ : ℕ => Bool) (Small.fixed _ _ _) E₀ keep fun _ _ _ _ => 0) ∧
      (∀ l : List (F320 × F320), ∀ s ∈ shard 18 l, s ⊆ l) ∧
      Spends (shard 18) (visitor 10 (Toy.mute (L 1).rel (Two (fun _ : Bool × F320 => F320) fun _ : ℕ => Bool)) (.inl (true, 0)))
        (2 ^ 64) (2 ^ 40) 1 1 1 4 2 :=
  ⟨(ascon_sized.1 F320 _).1, Core.Proof.whole_random _, fun _ => Small.gaps.1 _ _ _ _ _ _ _, shard_sub _, visitor_spends ..⟩
end
section
open Anchored Toy
/-- With Ascon, marks and shares in a field of 2^176 elements, the test by inverses is sound for 2^40 links and the bound holds at 2^-134. -/
theorem marks : ∃ (W : Type) (_ : Field W) (_ : Algebra (ZMod 2) W) (_ : Fintype W) (_ : Module (ZMod 2) F320)
    (_ : Fintype (Link F320 →ₗ[ZMod 2] W)) (c : Cipher (KeyBit false → ZMod 2) F320 W) (H : Hash ℕ Seed F320 Bool Bool)
    (ρ : Changed.Rule F320 Bool (List F320 × Bool × Bool)), c.E = E ∧ card W = 2 ^ 176 ∧ ρ.mark.Surjective ∧
    (Changed.inverse F320 W).Sound (2 ^ 40) ((3 * (2 ^ 40 : ℕ) - 2 + (2 ^ 40 : ℕ) / 2) / card W) ∧
    Changed.Bound (n := 1) c (Changed.inverse F320 W) H (·.2) (2 ^ 40) (1 / 2 ^ 134) id
      (fun o shown γ => o.Passes c H ρ shown γ ∧ ¬ o.Agrees c H ρ) (·.suspects c H ρ) (·.Holds c H) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let W := GaloisField 2 176
  let _ : Fintype W := .ofFinite _
  have : Finite (Link F320 →ₗ[ZMod 2] W) := .of_injective _ DFunLike.coe_injective
  let _ : Fintype (Link F320 →ₗ[ZMod 2] W) := .ofFinite _
  have k : card W = 2 ^ 176 := card_eq_nat_card.trans (GaloisField.card 2 176 (by decide))
  obtain ⟨-, s, b⟩ := Changed.no_sums F320 W
  exact ⟨W, _, _, _, _, _, ⟨E, (cipher false).cut, (cipher false).P, 0⟩, ⟨fun _ => 1, fun _ => 1, fun _ => (1, 0), fun _ y _ => y, (·.2.1), fun _ _ => 1⟩,
    ⟨id, fun r y => y ∈ r.1⟩, rfl, k, Function.surjective_id, s _ (by positivity), (b k inferInstance _ _ _ _ _ _ _ _ _ _ _ 1).1⟩
/-- The bad events of Theorem 3 are reachable on the small directories: two entries with one digest, and a challenge that cancels, with
marks and without. An honest update succeeds its registration, and the honest histories agree under paths. -/
theorem events : (∃ b, Break.Holds Small.c Small.H₂ b) ∧ (∃ i, Cancels Small.c Small.H₀ (Small.late.closing i) Small.γ₀) ∧
    (∃ x γ, Changed.Cancels Small.c (.ofSum Changed.Small.G₀) Small.H₀ Changed.Small.ρ x γ) ∧
    Changed.Succeeds Small.c Small.H₀ Changed.Small.ρ 1 Small.p₀ Changed.Small.reg Changed.Small.upd ∧ Small.rooted.Agrees Small.c Small.H₀ := by
  refine ⟨⟨.digest (Small.p₀, 0, ⟨0, 0, 0, .update, 0, 0⟩) (Small.p₀, 0, ⟨0, 0, 0, .update, 1, 0⟩), by decide +kernel, rfl⟩, ?_, ?_,
    by unfold Changed.Succeeds; decide +kernel, by unfold Rooted.Agrees; decide +kernel⟩
  · obtain ⟨⟨w, -, p, nb⟩, n⟩ := Small.late_links
    exact Classical.not_forall_not.1 fun h => n (grows _ _ _ _ _ _ _ _ _ _ _ _ _ w _ Small.setting ((lax_nothing ..).1 p) h nb)
  · obtain ⟨⟨w, -, p, nb⟩, n⟩ := Changed.Small.late_choice.1 0
    by_contra h
    exact n (Changed.grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w _ Small.setting ((Changed.lax_nothing ..).1 p) (fun i x => h ⟨_, _, x⟩) nb).1
end

/-! ## Servers that hash -/
section
open Post Anchored
variable {G X Y Z O S W : Type} {R : G → Type} {V : Z → Type}
/-- Hash a point of the proofs, and print `o`. -/
def hasher (z : Z) (o : O) : World R V O := (fun _ => o) <$> call (Sum.inr z)
theorem hasher_counted (z : Z) (o : O) (a q d) : Qrom.Counted a Sum.isRight 1 q d 1 (hasher (R := R) (V := V) z o) :=
  counted (by exact ⟨le_rfl, fun _ => trivial⟩) q d
/-- Hash a point of the proofs, ask for a challenge, and print `o`. -/
def turner (z : Z) (x : X) (o : O) : World (Two R fun _ : X => Y) V O := do
  let _ ← call (Sum.inr z); let _ ← call (Sum.inl (Sum.inr x)); pure o
theorem tagged_sound (rel : S → W → Prop) (E₀) : Post.Sound (tagged rel) E₀ fun _ _ _ => 0 := fun _ _ _ _ _ _ _ _ _ _ =>
  (pr_zero _ (Hop.leaves_bind (Hop.leaves_true _) fun x _ _ a => a.2 ⟨x.2.1, (@of_decide_eq_true _ (_) a.1).1⟩)).le
theorem small_work : Core.work (2 ^ 40 : ℕ) (2 ^ 20 : ℕ) ((1 : ℕ) + 2 ^ 65) ≤ 2 ^ 100 := by
  have a : √(((1 : ℕ) : ℝ) + 2 ^ 65) ≤ 2 ^ 33 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have b : √(((2 ^ 40 : ℕ) : ℝ) * (2 ^ 20 : ℕ)) ≤ 2 ^ 30 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  exact (pow_le_pow_left₀ (by positivity) (add_le_add a (mul_le_mul_of_nonneg_left b zero_le_two)) 2).trans (by norm_num)
abbrev Side := Env.random fun _ : Unit => unif Bool
/-- The premises of the audit hold for the Ascon directory with digests, at its own error, against servers that hash and answer two lookups with no proof. -/
theorem audits (long : Bool) : let Ψ := (Form.digests : Form covered (rotating' long)).suite (exact' long) 1058
    let z : Ψ.Z := ⟨some none, .one (0 : Bits (Fin 256))⟩
    let a : Pub Seed F320 × Merkle.Path F320 ℕ ℕ := (⟨false, 0, 0, 0, 1, 0⟩, ⟨0, some 0, [], none⟩)
    Post.Sound Ψ.Γ Ψ.E₀ Ψ.sound ∧ (∀ s π, NoDraw (Ψ.Γ.verify s π)) ∧ Core.Whole Ψ.E₀ ∧ Nonempty Ψ.P ∧
    (∀ k p, ((Alternating.labelling (S := Seed) (E (long := long))).label k p).Injective) ∧ (∀ b, ¬ (bitTree (Pub Seed F320) ℕ).Holds b) ∧
    Core.Whole Side ∧ (bitTree (Pub Seed F320) ℕ).Apart ∧ Core.work (2 ^ 40 : ℕ) (2 ^ 20 : ℕ) ((1 : ℕ) + 2 ^ 65) ≤ 2 ^ 100 ∧
    Qrom.Counted Qrom.all Sum.isRight 1 (2 ^ 40) (2 ^ 20) 1 (hasher (R := fun _ : Unit => Bool) (V := Ψ.V) z
      (⟨[], 0, 1, a, a⟩ : Agreement.Twice F320 F320 (Pub Seed F320) _ ℕ ℕ Ψ.P)) ∧
    Qrom.Counted Qrom.all Sum.isRight 1 (2 ^ 40) (2 ^ 20) 1 (hasher (R := fun _ : Unit => Bool) (V := Ψ.V) z
      (⟨fun _ => a.1, fun _ => [(0, 0)], id, fun _ => none, [], 1, 0, 1, a, a⟩ : Agreement.Run F320 F320 (Pub Seed F320) _ ℕ ℕ Ψ.P)) :=
  let ⟨_, s, l, w, _⟩ := quantumPrivacy long; have := pub_countable
  ⟨s, l, w, proofs ⟨0, Nat.two_pow_pos 32⟩ none .., Agreement.one_to_one.1 _ _ _ _, bitTree_free _ _, Core.Proof.whole_random _,
    bitTree_apart _ _, small_work, hasher_counted .., hasher_counted ..⟩
/-- The premises of Theorem 3 against quantum queries hold at 2^40 links and 2^-159, for proofs that send the witness with its hash. -/
theorem quantumHistory : ∃ π, let c := mode π; let Γ := tagged (c.rel (S := Seed))
    let E₀ := Env.random fun _ : Ascon.Key (ZMod 2) × Ascon.Key (ZMod 2) => unif Bool
    let B := rotor (R := fun _ : Unit => Bool) Γ 0 ⟨false, 0, 0⟩ (.direct ⟨false, 0, 0, 0, 1, 0⟩ [], 0, true) (0 : ℕ)
    Setting F320 (Fin 160 → ZMod 2) ∧ (∀ s π, NoDraw (Γ.verify s π)) ∧ Core.Whole Side ∧ Core.Whole E₀ ∧ (0 : ℝ) ≤ 1 / 2 ^ 159 ∧
      c.Sums (2 ^ 40) (1 / 2 ^ 159) ∧ (bitTree (Pk Seed F320) F320).Apart ∧ (Post.Sound Γ E₀ fun _ _ _ => 0) ∧
      Qrom.Counted Qrom.all (· matches .inl (.inr _)) 1 (2 ^ 64) (2 ^ 40) 1 B ∧ Qrom.Counted Qrom.all Sum.isRight 1 (2 ^ 64) (2 ^ 40) 1 B ∧
      Qrom.Counted Qrom.all (· matches .inl (.inr _)) 1 (2 ^ 64) (2 ^ 40) 1 (Rooted.toFork <$> B) ∧
      Qrom.Counted Qrom.all Sum.isRight 1 (2 ^ 64) (2 ^ 40) 1 (Rooted.toFork <$> B) :=
  let ⟨c, s, _⟩ := ideal
  ⟨c, setting, fun _ _ _ => trivial, Core.Proof.whole_random _, Core.Proof.whole_random _, by positivity, s, bitTree_apart _ _, tagged_sound _ _,
    counted (by exact ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _ _, counted (by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _ _,
    counted (by exact ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _ _, counted (by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) _ _⟩
/-- The premises of Theorem 3 for an ideal permutation hold at Ascon's maps, for the same proofs and a server that also calls the permutation. -/
theorem idealHistory : let e := F320.lanes.symm.toAddEquiv.toAddMonoidHom
    let c := Ideal.cipher (e.comp Ideal.inShort) (e.comp Ideal.outShort) words (cipher false).short
    let Γ π := tagged ((c π).rel (S := Seed))
    let E₀ := Env.random fun _ : Ascon.Key (ZMod 2) × Ascon.Key (ZMod 2) => unif Bool
    let B : Prog _ (Two (fun _ : Bool × F320 => F320) _) _ := call (Sum.inl (true, 0)) >>= fun _ => Core.right
      (rotor (R := fun _ : Unit => Bool) (Γ 1) 0 ⟨false, 0, 0⟩ (.direct ⟨false, 0, 0, 0, 1, 0⟩ [], 0, true) (0 : ℕ))
    Ideal.Sized 128 (e.comp Ideal.inShort) (e.comp Ideal.outShort) ∧ Nat.card (cipher false).short.ker = 2 ^ 160 ∧
      Setting F320 (Fin 160 → ZMod 2) ∧ (bitTree (Pk Seed F320) F320).Apart ∧ Core.Whole Side ∧ Core.Whole E₀ ∧
      (∀ π, (Post.Sound (Γ π) E₀ fun _ _ _ => 0) ∧ ∀ s p, NoDraw ((Γ π).verify s p)) ∧
      Qrom.Counted Qrom.all Qrom.all 1 (2 ^ 64) (2 ^ 40) 3 B ∧ Leaves (fun o => o.a = .absent 0 ∧ o.a' = .absent 0) B :=
  ⟨(ascon_sized.1 F320 _).1, short_ker, setting, bitTree_apart _ _, Core.Proof.whole_random _, Core.Proof.whole_random _,
    fun _ => ⟨tagged_sound _ _, fun _ _ _ => trivial⟩,
    counted (by exact ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩⟩) _ _, fun _ _ _ => ⟨rfl, rfl⟩⟩
/-- The premises of Theorem 3 with marks hold for Ascon and the test by inverses at 2^40 links, for proofs that hash and a server that
asks for its challenge. -/
theorem markedHistory : ∃ (W : Type) (_ : Field W) (_ : Algebra (ZMod 2) W) (_ : Fintype W) (_ : Fintype (Link F320 →ₗ[ZMod 2] W))
    (c : Cipher (KeyBit false → ZMod 2) F320 W) (ε : ℝ), let t := Changed.inverse F320 W; let Γ := tagged (Changed.rel (S := Seed) c t)
    let g (e : ℕ) : Anchored.Gen Seed F320 W Bool (List F320) := ⟨⟨false, 0, 0⟩, e, [], id, 0, []⟩
    let o : Changed.Rooted ℕ _ Seed F320 W ((Link F320 →ₗ[ZMod 2] W) × W) Bool (List F320) (((KeyBit false → ZMod 2) × (KeyBit false → ZMod 2)) × Bool) ℕ 1 :=
      ⟨⟨![g 0, g 1], 1, [], 0, 0, 1, 0, 1, (.absent 0 : Answer (KeyBit false → ZMod 2) _ _ _), .absent 0, false⟩, id, ⟨false, 0, 0⟩, ⟨false, 0, 0⟩, [], []⟩
    let B (O : Type) (o' : O) : World (Changed.Others (fun _ : Unit => Bool) Seed F320 ((Link F320 →ₗ[ZMod 2] W) × W) Bool (List F320) Bool)
      (fun _ : (KeyBit false → ZMod 2) × (KeyBit false → ZMod 2) => Bool) O := turner 0 (o.closing 0) o'
    c.E = E ∧ ε ≤ 1 / 2 ^ 134 ∧ Setting F320 W ∧ 0 ≤ ε ∧ t.Sound (2 ^ 40) ε ∧ (bitTree (Pk Seed F320) F320).Apart ∧
      (∀ z, Γ.set Γ.start z = none) ∧ (∀ s π, NoDraw (Γ.verify s π)) ∧
      Law.Calls (· matches .inl (.inr _)) (B _ o) 1 ∧ Law.Calls (· matches .inl (.inr _)) (B _ o.toFork) 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let W := GaloisField 2 176
  let _ : Fintype W := .ofFinite _
  have : Finite (Link F320 →ₗ[ZMod 2] W) := .of_injective _ DFunLike.coe_injective
  let _ : Fintype (Link F320 →ₗ[ZMod 2] W) := .ofFinite _
  have k : card W = 2 ^ 176 := card_eq_nat_card.trans (GaloisField.card 2 176 (by decide))
  refine ⟨W, _, _, _, _, ⟨E, (cipher false).cut, (cipher false).P, 0⟩, _, rfl, ?_, ⟨inferInstance, CharTwo.add_self_eq_zero⟩, ?_,
    (Changed.no_sums F320 W).2.1 _ (by positivity), bitTree_apart _ _, fun _ => rfl, fun _ _ _ => trivial,
    ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  all_goals rw [k]; norm_num
/-- The players meet the page's counts in twelve generations, with shards of 2^18 and 2^16 rows and a work below 2^100. -/
theorem page (long : Bool) :
    let Ψ := (Form.digests : Form covered (rotating' long)).suite (exact' long) 1058
    let A := visitor 10 Ψ.Γ ⟨some none, .one (0 : Bits (Fin 256))⟩
    let Ψ' := (Form.digests : Form covered (anchoredJobs _ Seed long (ν := 18) (ν' := 16) num num 3)).suite (exact' long) 1812
    let A' := registrar 12 Ψ'.Γ ⟨some (.inr false), .one (0 : Bits (Fin 256))⟩
    Core.work (2 ^ 40 : ℕ) (2 ^ 20 : ℕ) ((1 : ℕ) + 2 ^ 65) ≤ 2 ^ 100 ∧ Queries Sum.isRight (2 ^ 40) (2 ^ 20) 1 A ∧
      (∀ b, Law.Calls onProve (run (shard 18) b A) (2 ^ 40)) ∧ Orders A' 1 1 0 ∧ Asks Sum.isRight (2 ^ 40) (2 ^ 20) 1 A' ∧
      (∀ l : List (F320 × F320), ∀ s ∈ shard 18 l, s ⊆ l) ∧
      (∀ l : List (AnchorRow F320), (∀ s ∈ shard 18 l, s ⊆ l) ∧ (shard 18 l).length ≤ 1) ∧
      ∀ l : List (CarryRow F320 (Fin 160 → ZMod 2)), (∀ s ∈ shard 16 l, s ⊆ l) ∧ (shard 16 l).length ≤ 1 :=
  ⟨small_work, (visitor_fits ..).2.2 _ _, fun b => lawCalls_mono ((visitor_fits ..).2.1 b) (by norm_num), (registrar_orders ..).1,
    (registrar_orders ..).2 _ _, shard_sub _, fun l => ⟨shard_sub _ l, le_rfl⟩, fun l => ⟨shard_sub _ l, le_rfl⟩⟩
end

/-! ## Further premises -/
section
open Post Anchored
/-- A prover that hashes a point and prints a statement with a proof. -/
def forger {G S W Z P K : Type} {R : G → Type} {V : Z → Type} {rel : S → W → Prop} (_Γ : System rel V P K) (z : Z) (x : S × P) :
    Nizk.World R V (S × P) := hasher z x
/-- The premises of Theorem 1 against quantum queries hold for an Ascon rotation and such a prover. -/
theorem quantumWrapper (long : Bool) : ∃ x, Sized ascon ∧ Fit ascon (((rotating long none).live ascon).lists _) ∧ (useOf long none).Reads ∧
    Quantum.Tabled Side Qrom.all ∧ Qrom.Counted (Sum.elim Qrom.all Qrom.all) Sum.isRight 1 (2 ^ 64) (2 ^ 40) 1
      (forger (R := fun _ : Unit => Bool) (useOf long none).system (.one (0 : Bits (Fin 256))) x) :=
  let ⟨m⟩ := (kept long).2; let w := wrapper long none
  ⟨(m.x.1, m.proof), w.1, w.2.1, w.2.2.1, Core.Proof.whole_tabled (Core.Proof.whole_random _) _, hasher_counted ..⟩
/-- The players and servers meet the counts for the AES directory with digests, in twelve generations. -/
theorem aesCounts : ∃ e, let Ψ := (Form.digests : Form (aesSet (2 ^ 32) 256) ((aesRotate _ Seed padding).jobs (ν := 18) num 3)).suite e 1386
    let z : Ψ.Z := ⟨some none, .one (0 : Bits (Fin 256))⟩
    let a : Block.Pub Seed Block × Merkle.Path Block ℕ ℕ := (⟨0, 0, 1, 0⟩, ⟨0, some 0, [], none⟩)
    Core.Whole (Env.random fun _ : Seed => unif Block) ∧ Core.work (2 ^ 40 : ℕ) (2 ^ 20 : ℕ) ((1 : ℕ) + 2 ^ 65) ≤ 2 ^ 100 ∧
    (∀ l : List (Block × Block), ∀ s ∈ shard 18 l, s ⊆ l) ∧ Queries Sum.isRight (2 ^ 40) (2 ^ 20) 1 (visitor 10 Ψ.Γ z) ∧ (∀ b, Law.Calls onProve (run (shard 18) b (visitor 10 Ψ.Γ z)) (2 ^ 40)) ∧
    Qrom.Counted Qrom.all Sum.isRight 1 (2 ^ 40) (2 ^ 20) 1 (hasher (R := fun _ : Unit => Bool) (V := Ψ.V) z
      (⟨[], 0, 1, a, a⟩ : Agreement.Twice Block Block (Block.Pub Seed Block) _ ℕ ℕ Ψ.P)) ∧
    Qrom.Counted Qrom.all Sum.isRight 1 (2 ^ 40) (2 ^ 20) 1 (hasher (R := fun _ : Unit => Bool) (V := Ψ.V) z
      (⟨fun _ => a.1, fun _ => [(0, 0)], id, fun _ => none, [], 1, 0, 1, a, a⟩ : Agreement.Run Block Block (Block.Pub Seed Block) _ ℕ ℕ Ψ.P)) :=
  ⟨Aes.exact .., Core.Proof.whole_random _, small_work, shard_sub _, (visitor_fits ..).2.2 _ _, fun b => lawCalls_mono ((visitor_fits ..).2.1 b) (by norm_num), hasher_counted .., hasher_counted ..⟩
/-- For Ascon itself only the trivial values are shown. The page's values are assumptions, which `ideal` meets for some permutation. -/
theorem asconTrivial (long : Bool) : (cipher long).Sums (2 ^ 40) 1 ∧ (cipher long).Few (2 ^ (128 + 8 * long.toNat)) :=
  ⟨fun _ _ _ => ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ Core.outer_le_one ..), fun _ _ =>
    (Set.encard_le_encard (Set.subset_univ _)).trans_eq (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, card_fun, ZMod.card, card_fin])⟩
/-- A distinguisher on entry keys that calls the permutation, hashes the points of a place and asks for its values meets the budget. -/
theorem sealing : let D : Prog _ (Two (fun _ : Bool × F320 => F320) (Two (All.Ans ℕ Seed F320 ℕ Bool Bool fun _ : ℕ => Bool)
      fun _ : Pk Seed F320 × F320 => Option (Fin 4 → F320))) Prop := do
      let h : Fin 4 → F320 ← call (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (⟨false, 0, 0⟩, 0)))))))
      let v : Option (Fin 4 → F320) ← call (Sum.inr (Sum.inr (⟨false, 0, 0⟩, 0)))
      let y : F320 ← call (Sum.inl (true, h 0)); pure (v.map (· 0) = some y)
    Core.Whole (Env.random fun _ : ℕ => unif Bool) ∧
    Budget Sum.isLeft (fun _ => false) (· matches .inl (.inl (.inl (.inr (.inl _))))) Sum.isRight D (2 ^ 64) (2 ^ 40) 1 (2 ^ 64) (2 ^ 40) 2 1 :=
  ⟨Core.Proof.whole_random _, counted (by exact ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by simp [Qrom.all], fun _ => trivial⟩⟩⟩) _ _,
    counted (by exact ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩) _ _,
    ⟨by decide, fun _ => ⟨by decide, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
/-- All oracles of the proofs of the three directories have tables, and the cut into full shards keeps exactly the rows. -/
theorem tables (long : Bool) : Nonempty ((z : _) → All (fun o => (orIdle (fun i => (rotating long i).piece ascon (exact long)) o).V) z) ∧
    Nonempty ((z : _) → All (fun o => (orIdle (fun i => (anchored long i).piece ascon (exact long)) o).V) z) ∧
    Nonempty ((z : _) → All (fun o => (orIdle (fun i => (blocks i).piece aes exactAes) o).V) z) ∧
    (∀ (l : List (F320 × F320)) a, a ∈ l ↔ ∃ s ∈ shard 18 l, a ∈ s) ∧ (∀ (l : List (Block × Block)) a, a ∈ l ↔ ∃ s ∈ shard 18 l, a ∈ s) ∧
    (∀ (l : List (AnchorRow F320)) a, a ∈ l ↔ ∃ s ∈ shard 18 l, a ∈ s) ∧
    ∀ (l : List (CarryRow F320 (Fin 160 → ZMod 2))) a, a ∈ l ↔ ∃ s ∈ shard 18 l, a ∈ s :=
  ⟨⟨fun z => (directoryLaw _ _ _ z).support_nonempty.some⟩, ⟨fun z => (directoryLaw _ _ _ z).support_nonempty.some⟩,
    ⟨fun z => (directoryLaw _ _ _ z).support_nonempty.some⟩, shard_mem _, shard_mem _, shard_mem _, shard_mem _⟩
/-- At Ascon's maps a simulator with three calls meets the premises of Lemma 2 for an ideal permutation. -/
theorem simulator : let e := F320.lanes.symm.toAddEquiv.toAddMonoidHom
    (Theft.Small.caller 0 true (e.comp Ideal.inShort) (e.comp Ideal.outShort)).Simulates id 2 1 ∧ 2 + 2 * 1 + 2 ≤ 2 ^ 319 ∧
      Ideal.Sized 128 (e.comp Ideal.inShort) (e.comp Ideal.outShort) :=
  ⟨(Theft.Small.caller_passes ..).1, (by decide : 6 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right two_pos (by decide)), (ascon_sized.1 F320 _).1⟩
open Changed.Small Toy in
/-- All premises under which a server passes hold for the small tree with a malformed update. -/
theorem confinable : Setting F8 F8 ∧ ρ.mark.Surjective ∧ (∀ l : List F8, ∃ r, ∀ y, ρ.out r y ↔ y ∈ l) ∧ Small.c.opens (Small.H₀.pub old.pk) 1 ∧
    Small.c.opens (Small.H₀.pub Small.p₁) 3 ∧ Small.p₁.odd = false ∧ (old.entries.map (·.1)).Nodup ∧
    (∀ a ∈ old.anchors, Small.c.anchorOk (Small.H₀.pub old.pk) 1 (Small.H₀.anchorRow old.pk a)) ∧
    (old.entries.map fun a => (Changed.gives Small.c Small.H₀ ρ 1 (old.pk, a)).1).Nodup :=
  let ⟨a, b, c, d, e⟩ := confined; ⟨Small.setting, a, b, c, d, rfl, e⟩
open Anchored.Small Toy in
/-- The premises of Lemmas 3 and 4 hold on the small directory, with its rotation of two names and a lookup after it. -/
theorem lemmas : ∃ w : Proved c Bool, let g' := shared H₀ γ₀ old new
    Setting F8 F8 ∧ H₀.Audited w.shown old 2 ∧ H₀.Audited w.shown g' 4 ∧ H₀.Carried w.shown old g' (γ₀, ()) ∧
      ¬ Cancels c H₀ (closing old g') γ₀ ∧ (∀ b ∈ suspects c H₀ w.keys ![old, g'] [], ¬ b.Holds c H₀) ∧
      1 ∈ w.keys ∧ c.opens (H₀.pub old.pk) 1 ∧ 3 ∈ w.keys ∧ c.opens (H₀.pub g'.pk) 3 ∧ old.anchors ≠ [] ∧
      Anchored.Accepts c H₀ false w.shown g' 3 1 full ∧
      ∀ b ∈ suspects c H₀ w.keys (fun _ : Fin 1 => g') (full.rebuilt c H₀ 1 g'.pk), ¬ b.Holds c H₀ := by
  obtain ⟨⟨w, -, p, -⟩, n, -⟩ := Small.honest
  obtain ⟨p, -, -, -, -, -, a⟩ := (lax_nothing ..).1 p
  have key (g : Gn) (stop) (h : H₀.Audited w.shown g stop) (x) (m : x ∈ g.anchors) : g.pk.c ∈ w.keys := by
    obtain ⟨l, s, -⟩ := h.anchors x m
    obtain ⟨⟨⟨_, k⟩, r⟩, y, rfl⟩ := List.mem_map.1 s
    have e : ∀ k : F8, F8.E k 0 = k := by decide +kernel
    exact List.mem_flatMap.2 ⟨_, y, ((e _).symm.trans r.1 : k.1 = g.pk.c) ▸ .head _⟩
  exact ⟨w, Small.setting, (p.closed 0).2.1, p.last, (p.closed 0).2.2, n 0 _, no_break nofun,
    key old _ (p.closed 0).2.1 (Small.entry H₀ p₀ 3 1 0 .registered 1 0) (by decide +kernel), by unfold Cipher.opens; decide +kernel,
    key _ _ p.last (Small.entry H₀ p₁ 1 1 2 .carried 3 2) (by decide +kernel), by unfold Cipher.opens; decide +kernel, by decide +kernel, a,
    no_break (by decide +kernel)⟩
end

section
open Post Anchored
/-- The premises of the audit and of the bounds on two keys for an ideal permutation hold at Ascon's maps, for proofs that hash and
players that call the permutation. -/
theorem idealAudit : let e := F320.lanes.symm.toAddEquiv.toAddMonoidHom
    let Γ π := tagged (Alternating.labelling (S := Seed) (Ideal.keyed (e.comp Ideal.inShort) (e.comp Ideal.outShort) π)).rel
    let E₀ := Env.random fun _ : Ascon.Key (ZMod 2) × Ascon.Key (ZMod 2) => unif Bool
    let p : Pub Seed F320 := ⟨false, 0, 0, 0, 1, 0⟩; let a : Pub Seed F320 × Merkle.Path F320 ℕ ℕ := (p, ⟨0, some 0, [], none⟩)
    let B (O : Type) (o : O) : Prog _ (Two (fun _ : Bool × F320 => F320) (Two (fun _ : Unit => Bool)
      fun _ : Ascon.Key (ZMod 2) × Ascon.Key (ZMod 2) => Bool)) O := call (Sum.inl (true, 0)) >>= fun _ => Core.right (hasher 0 o)
    let run : Agreement.Run F320 F320 (Pub Seed F320) _ ℕ ℕ ((Ascon.Key (ZMod 2) × Ascon.Key (ZMod 2)) × Bool) :=
      ⟨fun _ => p, fun _ => [(0, 0)], id, fun _ => none, [], 1, 0, 1, a, a⟩
    Ideal.Sized 128 (e.comp Ideal.inShort) (e.comp Ideal.outShort) ∧ Core.Whole Side ∧ Core.Whole E₀ ∧
      (∀ π, (Post.Sound (Γ π) E₀ fun _ _ _ => 0) ∧ ∀ s x, NoDraw ((Γ π).verify s x)) ∧ (bitTree (Pub Seed F320) ℕ).Apart ∧
      Qrom.Counted Qrom.all Qrom.all 1 (2 ^ 64) (2 ^ 40) 2 (B _ run) ∧ Leaves (·.e' < 2) (B _ run) ∧
      Quantum.Tabled (Core.beside Side E₀) Qrom.all ∧ Qrom.Counted Qrom.all Sum.isLeft 1 (2 ^ 64) (2 ^ 40) 1 (B _ [p]) ∧
      Leaves (·.length ≤ 1) (B _ [p]) :=
  ⟨(ascon_sized.1 F320 _).1, Core.Proof.whole_random _, Core.Proof.whole_random _, fun _ => ⟨tagged_sound _ _, fun _ _ _ => trivial⟩,
    bitTree_apart _ _, counted (by exact ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩) _ _, fun _ _ => Nat.one_lt_two,
    Core.Proof.whole_tabled (Core.Proof.whole_beside (Core.Proof.whole_random _) (Core.Proof.whole_random _)) _,
    counted (by exact ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩) _ _, fun _ _ => le_rfl⟩
open Changed.Small Toy in
/-- The premises of Theorem 3 with marks, given the keys, hold on the small directory, and its second generation holds a marked anchor. -/
theorem marked : ∃ w : Changed.Proved Small.c (.ofSum G₀) Bool, Setting F8 F8 ∧ hit.Passes Small.c Small.H₀ ρ w.shown (fun _ => (2, ())) ∧
    (∀ i, ¬ Changed.Cancels Small.c (.ofSum G₀) Small.H₀ ρ (hit.closing i) 2) ∧
    (∀ b ∈ hit.suspects Small.c Small.H₀ ρ w.keys, ¬ b.Holds Small.c Small.H₀) ∧ ∃ b ∈ (hit.g 1).entries, ρ.Marked b.2 :=
  let ⟨⟨w, _, p, nb⟩, n, _⟩ := malformed
  ⟨w, Small.setting, (Changed.lax_nothing ..).1 p, fun i => n i _, nb, by decide +kernel⟩
theorem visitor_fronts {G U Y Key Pub Z P K : Type} {R : G → Type} {V : Z → Type} {L : Labelling R U Y Key Pub} (Γ : System L.rel V P K)
    (z : Z) (b q d) : Fronts Sum.isRight q d 1 2 4 2 (Prod.fst <$> run (shard 18) b (visitor 0 Γ z)) := by
  refine ⟨counted (Law.calls_map.2 ?_) _ _, Law.calls_map.2 ?_, Law.calls_map.2 ((visitor_spends 0 Γ z q d).labels b),
    Law.calls_map.2 ((visitor_fits 0 Γ z).2.1 b)⟩
  all_goals simp [run, visitor, shard, front, onMark, onPub, Law.Calls, call, Prog.bind_eq, Prog.map_eq, Prog.bind, Prog.serve, pure]
open Anchored.Small Toy in
/-- The front of the Ascon directory under the player above meets its counts, and on the small directory a walk leads through an update. -/
theorem walks (long b : Bool) : Fronts Sum.isRight (2 ^ 64) (2 ^ 40) 1 2 4 2 (Prod.fst <$> run (shard 18) b (visitor 0
      ((Form.digests : Form covered (rotating' long)).suite (exact' long) 1058).Γ ⟨some none, .one (0 : Bits (Fin 256))⟩)) ∧
    Anchored.Leads c H₀ 1 old (Small.entry H₀ p₀ 3 1 0 .registered 1 0) [Small.entry H₀ p₀ 6 1 1 .update 2 1] (7, 1, 2) :=
  ⟨visitor_fronts .., by decide +kernel, rfl, by decide +kernel, by unfold Anchored.Leads; decide +kernel⟩
end

/-! ## The totals for ideal primitives -/
section
open Post Anchored
theorem work_le {d c : ℝ} (hd : d ≤ 2 ^ 20) (hc : c ≤ 2 ^ 66) : Core.work (2 ^ 40 : ℕ) d c ≤ 2 ^ 100 := by
  have a : √c ≤ 2 ^ 33 := Real.sqrt_le_iff.2 ⟨by positivity, hc.trans (by norm_num)⟩
  have b : √(((2 ^ 40 : ℕ) : ℝ) * d) ≤ 2 ^ 30 :=
    Real.sqrt_le_iff.2 ⟨by positivity, (mul_le_mul_of_nonneg_left hd (by positivity)).trans (by norm_num)⟩
  exact (pow_le_pow_left₀ (by positivity) (add_le_add a (mul_le_mul_of_nonneg_left b zero_le_two)) 2).trans (by norm_num)
theorem shape_nonneg (trees : Bool) : 0 ≤ shapeErr trees (2 ^ 100) := by
  unfold shapeErr Post.cipherErr hideErr Vole.chained; split <;> positivity
/-- The premises of the three totals hold in twelve generations at the work 2^100, for fixed proofs and players that call the
primitive: at Ascon's maps, at an ideal cipher on AES's keys and blocks, and for the anchored directory. -/
theorem totals (keep trees : Bool) : let E₀ := Env.random fun _ : ℕ => unif Bool; let V := fun _ : ℕ => Bool
    let L (E : BitVec 128 → Equiv.Perm Nets.Block) := Block.labelling (S := Seed) E padding
    let A := registrar 12 (Toy.mute ((mode 1).rel (S := Seed)) (Two (fun _ : Bool × F320 => F320) V)) (.inl (true, 0))
    (Core.Whole E₀ ∧ 0 ≤ 5 * shapeErr trees (2 ^ 100) ∧ 0 ≤ 6 * shapeErr trees (2 ^ 100)) ∧
    (Spends (shard 18) (visitor 10 (Toy.mute (Alternating.labelling (S := Seed) (mode 1).E).rel (Two (fun _ : Bool × F320 => F320) V))
        (.inl (true, 0))) (2 ^ 40) (2 ^ 20) 1 1 1 4 2 ∧
      Core.work (2 ^ 40 : ℕ) (max (2 ^ 20 : ℕ) (4 + 1 : ℕ)) (1 + 1 * 1 + 2 * 4 + 13 : ℕ) ≤ 2 ^ 100) ∧
    (card (BitVec 128) = 2 ^ 128 ∧ card Nets.Block = 2 ^ 128 ∧ Core.Whole (Env.random fun _ : Seed => unif Nets.Block) ∧
      (∀ E, Post.Hides (Toy.mute (L E).rel V) (Small.fixed _ _ _) E₀ keep fun _ _ _ _ => 0) ∧
      (∀ l : List (Nets.Block × Nets.Block), ∀ s ∈ shard 18 l, s ⊆ l) ∧
      Spends (shard 18) (visitor 10 (Toy.mute (L 1).rel (Two (fun _ : BitVec 128 × Bool × Nets.Block => Nets.Block) V)) (.inl (0, true, 0)))
        (2 ^ 40) (2 ^ 20) 1 1 1 4 2 ∧ Core.work (2 ^ 40 : ℕ) (2 ^ 20 : ℕ) (1 + 3 * 4 + 24 : ℕ) ≤ 2 ^ 100) ∧
    Setting F320 (Fin 160 → ZMod 2) ∧ (unif F320).map words = unif _ ∧
      (∀ π, Post.Hides (Toy.mute ((mode π).rel (S := Seed)) V) (Small.fixed _ _ _) E₀ keep fun _ _ _ _ => 0) ∧
      Orders A 1 1 0 ∧ Asks Qrom.all (2 ^ 40) (2 ^ 20) 1 A ∧
      Core.work (2 ^ 40 : ℕ) (max (2 ^ 20 : ℕ) (0 + 48 * 1 + 1 : ℕ)) (1 + 2 * 0 + 180 * 1 + 13 : ℕ) ≤ 2 ^ 100 := by
  have n := shape_nonneg trees
  refine ⟨⟨Core.Proof.whole_random _, by positivity, by positivity⟩, ⟨visitor_spends .., work_le (by norm_num) (by norm_num)⟩,
    ⟨(card_congr BitVec.equivFin.toEquiv).trans (card_fin _), by simp, Core.Proof.whole_random _, fun _ => Small.gaps.1 _ _ _ _ _ _ _, shard_sub _, visitor_spends ..,
      work_le (by norm_num) (by norm_num)⟩, setting, (Primitive.sizes.1 F320 _).2, fun _ => Small.gaps.1 _ _ _ _ _ _ _,
    (registrar_orders ..).1, counted ?_ _ _, work_le (by norm_num) (by norm_num)⟩
  refine ⟨by simp [Qrom.all], fun _ => ⟨by simp, fun r => ?_⟩⟩; cases r
  all_goals first | trivial | exact ⟨by simp, fun _ => trivial⟩
end

namespace Bytes
open Vrf.Transparency.Bytes Vrf.Vole.Sound
theorem made (cap : ℕ) (hc : 384 ≤ cap) (long : Bool) (k : Key long) (u : F320) : ∃ (g : Full cap) (p : Bytes.Pub) (π : Common.Bytes),
    let s := (long, Claim.labels p [(u, (Bytes.keys long).label k p u)])
    rel s ⟨long, k, k⟩ ∧ Live s ∧ (job (cap := cap) builds 3 s.1 s.2).ok ∧ (∀ p ∈ s.2.says.pubs, Vole.val g (hashed p) = true) ∧
      some π ∈ (Common.fixed g ((system builds 3 2 (2 ^ 32)).prove s ⟨long, k, k⟩)).support := by
  obtain ⟨h₀, lv⟩ := live_pin long
  obtain ⟨v, hv⟩ : ∃ v : Fin (2 ^ cap), (Form.pass 0 (v.val % 2 ^ 137)).filter (Form.seeds ·.2 ≤ 106) ≠ none := by
    by_contra n
    have := Back.share (cap := cap) (by omega) 0
    simp only [not_exists] at n
    simp only [n, frac] at this
    norm_num at this
  have lt : num320 (h₀ + 1) < 2 ^ cap := (num320_lt_pow _).trans_le (Nat.pow_le_pow_right two_pos (le_trans (by decide) hc))
  let g : Full cap := fun | .seed _ => ⟨_, lt⟩ | _ => v
  let p := Vole.val g (pub 0 (E k (h₀ + 1)))
  have ph : p.h = h₀ + 1 := (el_mod _).trans (el_num320 _)
  have live : Live (long, Claim.labels p [(u, (Bytes.keys long).label k p u)]) := lv _ (by simp [Claim.says, Says.pubs, ph])
  have ok : (job (cap := cap) builds 3 long (.labels p [(u, (Bytes.keys long).label k p u)])).ok := show 1 ≤ 3 by decide
  have kd := kind (h := builds) (D := 3) (cap := cap) (long, .labels p [(u, (Bytes.keys long).label k p u)]) ok
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hv
  obtain ⟨e, s⟩ := Option.filter_eq_some_iff.1 hy
  have one (x : Item cap) (co w) : ∃ π, Vole.val g (x.F.proveTo 1 co x.s w) = some π := by
    have key (σ a h) : ∃ r, Vole.val g (x.F.find σ a h (List.range 1)) = some r := by
      obtain ⟨o, ho⟩ : ∃ o, Vole.val g (x.O.T.reveal σ a 0 y.2) = some o :=
        ⟨_, (congrArg (Vole.val g) (if_neg (not_lt.2 (of_decide_eq_true s)))).trans ((val_bind ..).trans ((val_bind ..).trans rfl))⟩
      rw [val_find, List.range_one, List.findSome?_cons, show g (.last h 0) = v from rfl, e, Option.bind_some, ho]
      exact ⟨_, rfl⟩
    rw [Form.proveTo, val_bind, val_bind, val_bind, val_map]
    exact (key _ _ _).elim fun r a => ⟨_, congrArg (Option.map _) a⟩
  obtain ⟨π, hπ⟩ := one (jobOf builds 3 (long, .labels p [(u, (Bytes.keys long).label k p u)])).toItem (read fun _ : Fin 2048 => 0) _
  refine ⟨g, p, π, ((rel_pin long p p _ k k).2.1).2 ⟨by rw [ph]; rfl, rfl, by simp⟩, live, ok, ?_, ?_⟩
  · simpa [Claim.says, Says.pubs] using hashed_pub 0 _
  · rw [prove_eq ok live]
    exact (mem_fixed_bind g).2 ⟨fun _ => 0, by simp [Common.fixed, sample], (mem_fixed_val g (kd.plain.proveTo ..).1).2 (Back.proveTo_more (by norm_num) hπ).symm⟩
/-- On some table a true lookup of one label is within the limits, its key holds its hashes, and the prover returns a proof. -/
theorem served (long : Bool) : ∃ (cap : ℕ) (g : Full cap) (s : Bool × Claim) (w : Σ long, Keys2 long) (π : Common.Bytes) (p : Bytes.Pub),
    2 ^ 15 + 320 * 3 ≤ cap ∧ s.1 = long ∧ rel s w ∧ Live s ∧ (job (cap := cap) builds 3 s.1 s.2).ok ∧
      (∀ p ∈ s.2.says.pubs, Vole.val g (hashed p) = true) ∧ s.2.says.pubs = [p] ∧ Vole.val g (hashed p) = true ∧
      some π ∈ (Common.fixed g ((system builds 3 2 (2 ^ 32)).prove s w)).support :=
  let ⟨g, p, π, a, b, c, d, e⟩ := made 33728 (by decide) long 0 1
  ⟨_, g, _, _, π, p, by decide, rfl, a, b, c, d, rfl, d p (.head _), e⟩
end Bytes
end Vrf.Transparency.Met
