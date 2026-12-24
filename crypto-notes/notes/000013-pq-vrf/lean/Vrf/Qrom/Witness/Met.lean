import Vrf.Qrom.Normal
import Vrf.Qrom.Counted
import Vrf.Core.Witness.Met
import Quantum.Witness.HideCase
/-! # The premises of the normal form hold together beside a random oracle -/
noncomputable section
namespace Vrf.Qrom.Normal.Met
open Classical Vrf.Core Vrf.Core.Table Function
open Quantum (Tabled Attacker)
open Common hiding right

section Sweep
open Quantum.Hiding.Wit
variable {I Q α : Type} {R : Q → Type} (z : I → Fin 64 → Q) (bit : (x : Q) → R x → ZMod 2) (last : I → Fin 2 → Quantum.Tree (regs 64) Q R α)
/-- One query on 64 points in superposition, a test of the state, and further steps. -/
def sweep : Attacker I Q R α :=
  ⟨regs 64, vec (flat 64), fun i => .layer {0} (fun v => .ask (z i v) fun y => .ret (bit _ y)) (.act 1 (test (vec (flat 64))) (last i))⟩
variable {z bit last}
theorem sweep_meets {o a : Q → Bool} {h} (u : ∀ i v, a (z i v)) (l : ∀ i b, (last i b).Caps o (Law.Plain a · 1) 0 0 h) :
    (sweep z bit last).Meets o (Law.Plain a · 1) 1 1 h :=
  ⟨mass_flat, fun i => ⟨fun v => ⟨u i v, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, test_keeps mass_flat, l i⟩⟩
theorem sweep_calls {m : Q → Bool} {n i} (u : ∀ v, m (z i v) = false) (l : ∀ b ψ, Law.Calls m ((last i b).shadow ψ) n) :
    Law.Calls m ((sweep z bit last).shadow i) n :=
  Hop.calls_le (Hop.calls_add (m := 0) (Hop.calls_each (n := 0) fun _ => ⟨(congrArg Bool.toNat (u _)).le, fun _ => trivial⟩) fun _ => trivial)
    (fun _ _ _ => l _ _) (by simp)
end Sweep

variable (N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
/-- One user of the table of hashed seeds, whose values are the seeds. -/
abbrev owner1 := (seeds N K C).system ((seeds N K C).lasting 1 true)
abbrev values := scheme.valued (seeds N K C) ((seeds N K C).lasting 1 true) fun _ _ _ => trivial
/-- The simulator draws the key, and ties it to the values that are open. -/
@[reducible] def tying : (owner1 N K C).Sim :=
  let val (x : Fin N) : (owner1 N K C).Reads Nothing (Option K) := right (call (R := fun _ => Option K) (0, x))
  { τ := Fin N → C, Z := Empty, V := Nothing, ν := fun _ => .pure (), start := (fun t => (fun _ => t, t)) <$> sample (unif _),
    oracle := fun z t => (·, t) <$> do if (← val z.1) = some z.2 then pure (t z.1) else left (left (call z)),
    defined := fun _ _ => pure true, agrees := fun _ t => pure (true, t),
    act := fun
      | .prove _ x _, _, t => (fun v => ((some (v.getD (Classical.arbitrary K)), ()), t)) <$> val x
      | .corrupt _, _, t => (fun v => (some fun x => (v x).getD (Classical.arbitrary K), t)) <$> each N val,
    keeps := fun | .prove .., _ | .corrupt _, _ => Hop.leaves_map _ fun _ => rfl }
theorem tying_still : (tying N K C).Still (fun _ => unif K) 2 :=
  (systemPlayed _ Unit _ _ (fun _ _ => pure True) (fun _ => unif K) true).2.2.2.2 _ 2 |>.1 (fun z t => by
    refine ⟨_, ?_, rfl⟩
    refine ⟨rfl, two_pos, fun v => ?_⟩
    show Law.Plain _ (if v = some z.2 then _ else _) _; split
    exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]) fun p => p.elim
variable {N K} (x : Fin N) (e : Fin 64 → K) (y : Y)
/-- It queries the outer hash at 64 guesses of a value, then hashes a seed and asks for the output. -/
def seeker : Attacker (Fin 1 → Fin N → C) _ (Above (S := owner1 N K C) id named (Y := Y)) Prop :=
  sweep (fun k v => .inl (.inr (named k (0, x), e v))) (fun | .inl (.inr _), u => if u = y then 1 else 0 | _, _ => 0) fun _ b =>
    .ask (.inl (.inl (x, e 0))) fun _ => .ask (.inr (.output (0, x))) fun o => .ret (b = 1 ∧ o = some y)
/-- An owner that queries the outer hash under the key c before it fixes that key, and one that names its claim itself. -/
def fixer (c : Fin N → C) : Attacker Unit _ (((seeds N K C).toVerifier.hashed Y).Fixes 1 Unit) (Fin 1 → Option K) :=
  sweep (fun _ v => .inl (.inr ((c, x), e v))) (fun | .inl (.inr _), u => if u = y then 1 else 0 | _, _ => 0) fun _ _ =>
    .ask (.inr (fun _ => c, ())) fun _ => .ret fun _ => some (e 0)
def chooser (c : Fin N → C) : Attacker Unit _ (Hash (fun _ : Fin N × K => C) (Point (seeds N K C).toVerifier) Y) (seeds N K C).Claim :=
  sweep (fun _ v => .inr ((c, x), e v)) (fun | .inr _, u => if u = y then 1 else 0 | _, _ => 0) fun _ _ => .ret (c, x, e 0)

/-- The premises of parts (a) to (c), of the classical case and of requests in superposition on the values. -/
def Outer : Prop := let S := owner1 N K C; let M := tying N K C; let W := values N K C; let A := seeker C Y x e y
  let o := (hashed S Y id named).mark
  Tabled (Env.random fun _ : Fin N × K => unif C) all ∧ M.Still (fun _ => unif K) 2 ∧ (∀ c t, Law.Plain all (M.defined c t) 0) ∧
  Spread (unif K) (1 / Fintype.card K) ∧ Spread (unif Y) (1 / Fintype.card Y) ∧ W.Short 0 ∧ W.val = S.output ∧
  (∀ g pk k x, fixed g (Option.isSome <$> (seeds N K C).eval pk k x) = fixed g (pure true)) ∧
  A.Caps o 1 1 1 1 ∧ A.Meets onHash (Law.Plain o · 1) 1 1 0 ∧ (∀ v : A.S.V, v + v = 0) ∧
  (∀ k, Law.Calls (!o ·) (A.tree k).skel 1 ∧ Law.Calls o (A.tree k).skel 1) ∧
  ∀ k, Counted o onHash 1 1 1 1 (A.shadow k) ∧ Counted Sum.isLeft onHash 1 1 1 1 (A.shadow k) ∧ Counted open' onHash 1 1 1 1 (A.shadow k)
/-- The premises of parts (f) and (g). -/
def Bias (c : Fin N → C) : Prop := haveI : Nonempty (Fin N) := ⟨x⟩
  (∀ u, mass (unif (Fin 1 → Fin N)) {xs | ∃ i, xs i = u} ≤ 1 / N) ∧ mass (unif Y) {y} ≤ 1 / Fintype.card Y ∧
  (fixer C Y x e y c).Caps Sum.isLeft 1 1 1 0 ∧ Counted Sum.isLeft onHash 1 1 1 0 ((fixer C Y x e y c).shadow ()) ∧
  (chooser C Y x e y c).Caps all 1 1 1 0 ∧ Counted all Sum.isRight 1 1 1 0 ((chooser C Y x e y c).shadow ())

theorem mass_one {α : Type} [Fintype α] [Nonempty α] (a : α) : mass (unif α) {a} = 1 / Fintype.card α := by
  simp [mass]
theorem outer_holds : Outer C Y x e y := by
  have c (m : _ → Bool) (h : ∀ z, m (.inl z)) (h' : m (.inr (.output (0, x))) = false) : (seeker C Y x e y).Caps m 1 1 1 1 :=
    sweep_meets (fun _ _ => h _) fun _ _ => ⟨by rw [h]; rfl, fun _ => ⟨by rw [h']; exact Nat.zero_le _, fun _ => trivial⟩⟩
  have n (a : _ → Bool) (h : ∀ z, a (.inl z)) (k) : Counted a onHash 1 1 1 1 ((seeker C Y x e y).shadow k) :=
    (counting.1 _ _ _ _ _ _ 1 1 1 1 (c Sum.isLeft (fun _ => rfl) rfl)).1 k _ _ (by rintro (_ | _) u; exacts [h _, nomatch u])
      (by rintro ((_ | _) | _) h <;> first | rfl | cases h)
  exact ⟨Core.Proof.whole_tabled (Core.Proof.whole_random _) _, tying_still _ _ _, fun _ _ => trivial, fun _ => by simp, fun _ => by simp,
    ⟨fun _ _ _ => trivial, fun _ p => p.elim⟩, rfl, fun _ _ _ _ => rfl, c _ (fun _ => rfl) rfl,
    sweep_meets (fun _ _ => rfl) fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, (by decide : ∀ v : ZMod 2, v + v = 0),
    fun _ => ⟨fun _ _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun k => ⟨n _ (fun _ => rfl) k, n _ (fun _ => rfl) k, n _ (fun _ => rfl) k⟩⟩
omit [Fintype C] [Nonempty C] in
theorem bias_holds (c) : Bias C Y x e y c := by
  have : Nonempty (Fin N) := ⟨x⟩
  have f : (fixer C Y x e y c).Caps Sum.isLeft 1 1 1 0 := sweep_meets (fun _ _ => rfl) fun _ _ => ⟨le_rfl, fun _ => trivial⟩
  have g : (chooser C Y x e y c).Caps all 1 1 1 0 := sweep_meets (fun _ _ => rfl) fun _ _ => trivial
  refine ⟨fun u => ?_, (mass_one y).le, f, (counting.1 _ _ _ _ _ _ 1 1 1 0 f).1 () _ _ (fun _ => id)
    (by rintro ((_ | _) | _) h <;> first | rfl | cases h), g, (counting.1 _ _ _ _ _ _ 1 1 1 0 g).1 () _ _ (fun _ => id) fun _ _ => rfl⟩
  have : {xs : Fin 1 → Fin N | ∃ i, xs i = u} = {fun _ => u} := by ext xs; simp [funext_iff, Fin.exists_fin_one, Fin.forall_fin_one]
  rw [this, mass_one]; simp

/-! ## The inner hash, and names with a digest -/
variable (X : Type) [Fintype X] (w : Fin 64 → X) [NeZero N]
/-- They query the inner hash at 64 inputs, hash a seed, and ask for a value or a proof. -/
def reader : Attacker (Fin 1 → Fin N → C) _ (Two (Hash (fun _ : Fin N × K => C) ((Fin N → C) × X) (Fin N)) (Values (seeds N K C) X 1).Reply) Prop :=
  sweep (fun k v => .inl (.inr (k 0, w v))) (fun | .inl (.inr _), u => if u = x then 1 else 0 | _, _ => 0) fun _ b =>
    .ask (.inl (.inl (x, e 0))) fun _ => .ask (.inr (.output (0, w 0))) fun o => .ret (b = 1 ∧ o = some (e 0))
abbrev hashedSeeds := hashedValues (seeds N K C) X 1 (fun _ _ _ => trivial) true false
def finder : Attacker (Fin 1 → Fin N → C) _ (Two (Hash (fun _ : Fin N × K => C) ((Fin N → C) × X) (Fin N))
    (probed (hashedSeeds (N := N) (K := K) C X) true).Reply) (Option ((Fin 1 × X) × K)) :=
  sweep (fun _ v => .inr (.peek (.inr (true, (0, w 0), e v)))) (fun | .inr (.peek (.inr _)), u => if u then 1 else 0 | _, _ => 0) fun _ _ =>
    .ask (.inl (.inl (x, e 0))) fun _ => .ask (.inr (.act (.prove 0 (w 1) ()))) fun r => .ret (r.1.map ((0, w 0), ·))
/-- The premises of parts (d) and (e), and of the counts of their reductions. -/
def Inner : Prop := let A := reader C x e X w; let B := finder C x e X w; let m := (probed (hashedSeeds (N := N) (K := K) C X) true).mark
  (∀ pk k u, NoDraw ((seeds N K C).eval pk k u)) ∧ (∀ pk k u, Law.Plain all ((seeds N K C).eval pk k u) 0) ∧
  A.Meets reading (Law.Plain all · 1) 1 1 1 ∧ A.Meets (!reading ·) (Law.Plain all · 1) 1 1 1 ∧
  B.Meets reading (Law.Plain m · 1) 1 1 1 ∧ B.Meets (!reading ·) (Law.Plain m · 1) 1 1 1
omit [Fintype C] [Nonempty C] [Fintype X] [NeZero N] in
theorem inner_holds : Inner C x e X w :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial,
    sweep_meets (fun _ _ => rfl) fun _ _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    sweep_meets (fun _ _ => rfl) fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    sweep_meets (fun _ _ => rfl) fun _ _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    sweep_meets (fun _ _ => rfl) fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩

variable (D : Type) [Fintype D] [Nonempty D]
variable (N K) in
/-- The table beside an oracle that gives a digest of each key. -/
@[reducible] def beside : Scheme _ (Hash (fun _ : Fin N × K => C) (Fin N → C) D) := (seeds N K C).via fun z => left (call z)
variable (N K) in
abbrev owner2 := (beside N K C D).system ((beside N K C D).lasting 1 true)
def digestOf (pk : Fin N → C) : Prog _ (Hash (fun _ : Fin N × K => C) (Fin N → C) D) D := right (call (R := fun _ => D) pk)
variable (N K) in
/-- The same simulator, which passes digests on. -/
@[reducible] def passing : (owner2 N K C D).Sim :=
  let val (x : Fin N) : (owner2 N K C D).Reads Nothing (Option K) := right (call (R := fun _ => Option K) (0, x))
  { τ := Fin N → C, Z := Empty, V := Nothing, ν := fun _ => .pure (), start := (fun t => (fun _ => t, t)) <$> sample (unif _),
    oracle := fun
      | .inl z, t => (·, t) <$> do if (← val z.1) = some z.2 then pure (t z.1) else left (left (left (call z)))
      | .inr pk, t => (·, t) <$> left (left (digestOf C D pk)),
    defined := fun _ _ => pure true, agrees := fun _ t => pure (true, t),
    act := fun
      | .prove _ x _, _, t => (fun v => ((some (v.getD (Classical.arbitrary K)), ()), t)) <$> val x
      | .corrupt _, _, t => (fun v => (some fun x => (v x).getD (Classical.arbitrary K), t)) <$> each N val,
    keeps := fun | .prove .., _ | .corrupt _, _ => Hop.leaves_map _ fun _ => rfl }
/-- It asks for the digest of the key, and queries the outer hash under it. -/
def namer (d : D) : Attacker (Fin 1 → Fin N → C) _ (Two (Hash (Hash (fun _ : Fin N × K => C) (Fin N → C) D) ((D × Fin N) × K) Y)
    ((owner2 N K C D).hashed Y id fun k c => (·, c.2) <$> digestOf C D (k c.1)).Reply) Prop :=
  sweep (fun _ v => .inl (.inr ((d, x), e v))) (fun | .inl (.inr _), u => if u = y then 1 else 0 | _, _ => 0) fun k b =>
    .ask (.inl (.inl (.inr (k 0)))) fun d' => .ask (.inr (.output (0, x))) fun o => .ret (b = 1 ∧ d' = d ∧ o = some y)
/-- The premises of the normal form with names that hold a digest from an oracle. -/
def Named (d : D) : Prop := let S := owner2 N K C D; let code (pk) (u : Fin N) := (·, u) <$> digestOf (K := K) C D pk
  Names (S := S) (fun k => each 1 fun i => digestOf C D (k i)) (fun k => named (X := Fin N) k.2) (fun k c => code (k c.1) c.2) ∧
  (passing N K C D).Still (fun _ => unif K) 2 ∧ Tabled (world (.random fun _ : Fin N × K => unif C) (Fin N → C) (unif D)) all ∧
  (∀ i, Counted (S.hashed Y id fun k c => code (k c.1) c.2).mark onHash 1 1 1 1 ((namer C Y x e y D d).shadow i)) ∧
  (∀ pk u, NoDraw (code pk u) ∧ Leaves (Prod.snd · = u) (code pk u)) ∧
  ∀ pk u, NoDraw (code pk u) ∧ Leaves (({y} : Set Y) ⊆ (fun _ => {y}) ·) (code pk u)
omit [NeZero N] [Fintype Y] [Nonempty Y] in
theorem named_holds (d) : Named C Y x e y D d := by
  have c : (namer C Y x e y D d).Caps Sum.isLeft 1 1 1 1 :=
    sweep_meets (fun _ _ => rfl) fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  refine ⟨(digestCases _ _ _ (beside N K C D) _ (digestOf C D) fun _ _ => trivial).1, ?_,
    Core.Proof.whole_tabled (Core.Proof.whole_beside (Core.Proof.whole_random _) (Core.Proof.whole_random _)) _,
    fun i => (counting.1 _ _ _ _ _ _ 1 1 1 1 c).1 i _ _ (by rintro (_ | _) u; exacts [rfl, nomatch u])
      (by rintro ((_ | _) | _) h <;> first | rfl | cases h), fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩,
    fun _ _ => ⟨fun _ => trivial, fun _ => subset_rfl⟩⟩
  refine (systemPlayed _ Unit _ _ (fun _ _ => pure True) (fun _ => unif K) true).2.2.2.2 _ 2 |>.1 ?_ fun p => p.elim
  rintro (z | pk) t <;> refine ⟨_, ?_, rfl⟩ <;> refine ⟨rfl, two_pos, fun v => ?_⟩
  · show Law.Plain _ (if v = some z.2 then _ else _) _; split
    exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]
  · trivial

/-! ## Simulators of the systems that the parts join -/
variable (N K) in
/-- A simulator of proofs. It keeps the values that it has read, and ties them to the key. -/
def proving : Prover (owner1 N K C) :=
  let val (x : Fin N) : Told (owner1 N K C) Nothing K := (·.getD (Classical.arbitrary K)) <$> right (call (R := fun _ => Option K) (0, x))
  { τ := (Fin N → C) × Set (Fin N × K), Z := Empty, V := Nothing, ν := fun _ => .pure (), start := fun k => pure (k 0, ∅),
    oracle := fun z t => if z ∈ t.2 then pure (t.1 z.1) else left (left (call z)), agrees := fun _ t => pure (true, t),
    act := fun
      | .prove _ x _, _, t => (fun v => ((some v, ()), t.1, insert (x, v) t.2)) <$> val x
      | .corrupt _, _, t => (fun v => (some v, t.1, {z | v z.1 = z.2})) <$> each N val,
    keeps := fun | .prove .., _ | .corrupt _, _ => Hop.leaves_map _ fun _ => rfl }
variable (N K) in
abbrev faking := faked (owner1 N K C) (sample (unif _))
variable (N K) in
def quietly : (quiet (owner1 N K C)).Sim := { faking N K C with }
variable (N K) in
/-- Simulators exist for the hashed scheme, the hashed tag and the system that publishes digests, whose values are short. The
premises on simulated proofs hold. -/
def Joined : Prop := let S := owner2 N K C D; let P := published S fun k => each 1 fun i => digestOf C D (k i)
  Nonempty (hashed (owner1 N K C) Y id named).Sim ∧ (∀ b, Nonempty (hashed ((tag N K C Y).system 1 b) Y id named).Sim) ∧
  (∃ M : (hashed P Y id fun k => named (X := Fin N) k.2).Sim, M.Still (fun _ => unif Y) 3) ∧
  (∃ W : Valued S, W.Short 0) ∧ (∀ z t, Law.Plain all ((proving N K C).oracle z t) 1) ∧ (quietly N K C).Still (fun _ => unif K) 1 ∧
  (faking N K C).Still (fun _ => unif K) 1
omit [NeZero N] in
theorem joined_holds (x : Fin N) (e : Fin 64 → K) (y : Y) (d : D) : Joined N K C Y D := by
  refine ⟨⟨simulator id named (tying N K C) fun _ => unif K⟩, fun b => ⟨simulator id named (Core.Witness.tagSim N K C Y b) fun _ => unif Y⟩,
    ⟨_, (pseudorandom _ _ Y _ _ _ id _ (unif Y) _ _ 2 (((digests _ _ _ _ _ (.random fun | .inl _ => unif C | .inr _ => unif D)).1 _ _).2 2
      (named_holds C Y x e y D d).2.1)).1⟩,
    ⟨scheme.valued (beside N K C D) _ fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ p => p.elim⟩, fun z t => ?_, ?_,
    (outside _ _ _ ∅ _ _).2.2⟩
  · by_cases h : z ∈ (t.2 : Set (Fin N × K))
    · exact (congrArg (Law.Plain all · 1) (if_pos h)).mpr trivial
    · exact (congrArg (Law.Plain all · 1) (if_neg h)).mpr ⟨rfl, one_pos, fun _ => trivial⟩
  · exact (systemPlayed _ Unit _ _ (fun _ _ => pure True) (fun _ => unif K) true).2.2.2.2 _ 1 |>.1
      (fun z _ => ⟨left (left (call z)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩) fun p => p.elim

/-- On the table of hashed seeds with 2^20 inputs, seeds of 128 bits, hashes of 512 bits and outputs of 256 bits, the premises on the outer
hash hold together, at attackers with one query on 64 points in superposition. -/
theorem outerMet : let e : Fin 64 → Fin (2 ^ 128) := Fin.castLE (by norm_num)
    Outer (N := 2 ^ 20) (Fin (2 ^ 512)) (Fin (2 ^ 256)) 0 e 0 ∧ Bias (N := 2 ^ 20) (Fin (2 ^ 512)) (Fin (2 ^ 256)) 0 e 0 0 :=
  ⟨outer_holds _ _ _ _ _, bias_holds _ _ _ _ _ _⟩
/-- The same for the inner hash on inputs of 256 bits, and for names with a digest of 256 bits. -/
theorem innerMet : let e : Fin 64 → Fin (2 ^ 128) := Fin.castLE (by norm_num)
    Inner (N := 2 ^ 20) (Fin (2 ^ 512)) 0 e (Fin (2 ^ 256)) (Fin.castLE (by norm_num)) ∧
    Named (N := 2 ^ 20) (Fin (2 ^ 512)) (Fin (2 ^ 256)) 0 e 0 (Fin (2 ^ 256)) 0 :=
  ⟨inner_holds _ _ _ _ _, named_holds _ _ _ _ _ _ _⟩
/-- On the same table, simulators exist for each system that the parts of the normal form build, and the premises on simulated proofs hold. -/
theorem joinedMet : Joined (2 ^ 20) (Fin (2 ^ 128)) (Fin (2 ^ 512)) (Fin (2 ^ 256)) (Fin (2 ^ 256)) := joined_holds _ _ _ 0 0 0 0
end Vrf.Qrom.Normal.Met
