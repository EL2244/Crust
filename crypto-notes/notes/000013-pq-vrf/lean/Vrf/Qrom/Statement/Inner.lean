import Vrf.Qrom.Statement.Checked
import Vrf.Qrom.Statement.Samples
import Quantum.Statement.HashChainRules
/-! # The inner hash (parts (d) and (e) of the normal form)

A scheme S on inputs u becomes a scheme on inputs x by u = H(pk, x). Assumptions on r random inputs for each user give the
assumptions on hashed inputs, through the simulator of the sample lemma.

The terms O(t³/|U|) are written out, and equal keys cost a term. In (d) the random function is
uniform, and there are no tests. The sets of inputs are finite. Slots and layers on the oracles below count in q and d. The reductions
hold a private random oracle and look up keys inside routines. -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right
variable {Q α : Type} {R : Q → Type} (S : Scheme Q R) (X : Type)

/-- The scheme on hashed inputs. -/
@[reducible] def inner : Scheme (Q ⊕ S.PK × X) (Hash R (S.PK × X) S.In) :=
  let H (pk : S.PK) (x : X) : Prog _ (Hash R (S.PK × X) S.In) S.In := right (call (R := fun _ => S.In) (pk, x))
  { S with
    In := X, keygen := left S.keygen, verify := fun pk x p => do left (S.verify pk (← H pk x) p),
    eval := fun pk k x => do left (S.eval pk k (← H pk x)), prove := fun pk k x a => do left (S.prove pk k (← H pk x) a) }
/-- The user with the key pk. -/
def holder {K : Type} {n : ℕ} (k : Fin n → K) (pk : K) : Option (Fin n) := if h : ∃ i, k i = pk then some h.choose else none
/-- All calls but those of the oracles below H: hashes of inputs, requests and checks. -/
def reading {P M : Type} : (Q ⊕ P) ⊕ M → Bool | .inl (.inl _) => false | _ => true
variable [Fintype S.In] [Nonempty S.In] [Fintype X] (n r : ℕ)

/-! ## Pseudorandom values -/
section Weak
/-- A system that gives outputs alone, and its simulator, which makes the public data. -/
@[reducible] def silent (T : System Q R) : System Q R := { T with
  Act := Empty, Ans := Nothing, act := fun _ a => a.elim, done := fun _ _ => true, opens := fun _ _ => False,
  Peek := Empty, Seen := Nothing, peek := fun _ p => p.elim }
def faked (T : System Q R) (fake : Prog Q R T.Pub) : (silent T).Sim :=
  { τ := Unit, Z := Empty, V := Nothing, ν := fun _ => pure (), start := (·, ()) <$> left (left fake),
    oracle := fun x _ => (·, ()) <$> left (left (call x)), defined := fun _ _ => pure true, agrees := fun a => a.elim,
    act := fun a => a.elim, peek := fun p => p.elim, keeps := fun a => a.elim }
variable [Fintype S.Out] [Nonempty S.Out]
/-- One input with its value for each user. -/
abbrev Row := Fin n → S.In × Option S.Out
/-- **Adv_weak(r):** keys with r uniform inputs each and their values, against made-up keys and values of random functions. -/
def weak (E : Env Q R) (fake : Prog Q R (Fin n → S.PK)) (D : (Fin n → S.PK) × (Fin r → Row S n) → Prog Q R Prop) : ℝ :=
  let pool : Prog Q R _ := sample (unif (Fin r → Fin n → S.In))
  |E.Pr (do
      let k ← each n fun _ => S.keygen; let u ← pool
      D (fun i => (k i).1, ← each r fun j => each n fun i => (u j i, ·) <$> S.eval (k i).1 (k i).2 (u j i))) -
    E.Pr (do
      let k ← fake; let u ← pool; let G ← sample (unif (Fin n → S.In → S.Out)); D (k, fun j i => (u j i, some (G i (u j i)))))|
abbrev Values := silent ((inner S X).system ((inner S X).lasting n))
/-- The game on hashed inputs from an oracle of rows. A hash under an honest key reads the input in the row at x, and a request
reads the value. Other hashes go to a private oracle. -/
def fromRows : Code (Fin n → S.PK) (Two (Hash R (S.PK × X) S.In) (Values S X n).Reply) Prop (Fin n → S.PK)
    (Samples.Both (Hash R (S.PK × X) S.In) X (Row S n)) Prop :=
  let row (x : X) : Prog _ (Samples.Both (Hash R (S.PK × X) S.In) X (Row S n)) (Row S n) := call (Sum.inr x)
  ⟨_, fun k => pure (k, k), fun c k => (·, k) <$> match c with
    | .inl (.inl x) => left (left (call x))
    | .inl (.inr z) => (holder k z.1).elim (left (right (call (R := fun _ => S.In) z))) fun i => (fun y => (y i).1) <$> row z.2
    | .inr (.output e) => (fun y => (y e.1).2) <$> row e.2, fun a _ => pure a⟩
end Weak
/-- **Part (d):** Adv_prf ≤ Adv_weak(r) + 24 t²/r + O(t³/|U|), for t = q + h hashes and requests. Requests may be made in
superposition, so the bound holds for Adv_sup. -/
def Weak : Prop := ∀ (Q X : Type) (R : Q → Type) (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] [Fintype X] [Fintype S.Out]
  [Nonempty S.Out] (n r : ℕ) (E : Env Q R) (fake : Prog Q R (Fin n → S.PK)) (A : Attacker _ _ (Two (Hash R (S.PK × X) S.In) (Values S X n).Reply) Prop) q d h,
  Tabled E all → (∀ pk k u, NoDraw (S.eval pk k u)) → A.Meets reading (Law.Plain all · 1) q d h → q + h ≤ r →
  let t := q + h; let B := Samples.simulator (A.inside (fromRows S X n)) t ((r - t) / (2 * t)) r False
  (faked ((inner S X).system ((inner S X).lasting n)) (left fake)).delta (world E _ (unif S.In)) (fun _ => unif S.Out) A.shadow ≤
    weak S n r E fake (fun i => aside (fun _ => unif S.In) (B.shadow i)) + 24 * t ^ 2 / r +
    Real.pi ^ 2 * (2 * q + h) ^ 3 / (3 * Fintype.card S.In) +
    E.Pr ((fun k => ¬ Injective fun i => (k i).1) <$> each n fun _ => S.keygen) + E.Pr ((¬ Injective ·) <$> fake) ∧
  B.Meets Sum.isRight (Law.Plain all · 1) q d h

/-! ## Values that are hard to predict -/
/-- The scheme in which a key comes with r uniform inputs, and serves these alone. **Adv_pool(r)** is its Adv_chk. -/
@[reducible] def pooled : Scheme Q R := { S with
  PK := S.PK × (Fin r → S.In), Leak := Option S.Leak, keygen := do let k ← S.keygen; pure ((k.1, ← sample (unif _)), k.2),
  verify := fun pk => S.verify pk.1, eval := fun pk k u => if u ∈ Set.range pk.2 then S.eval pk.1 k u else pure none,
  prove := fun pk k u a => if u ∈ Set.range pk.2 then (fun y => ((y.1.1, some y.1.2), y.2)) <$> S.prove pk.1 k u a
    else pure ((none, none), k) }
section Pool
variable (plain : ∀ pk k u, NoDraw (S.eval pk k u)) (corrupt asked : Bool)
def hashedValues := scheme.valued (inner S X) ((inner S X).lasting n corrupt asked) fun pk k _ _ =>
  Hop.noDraw_via (plain pk k _) fun _ _ => trivial
def poolValues := scheme.valued (pooled S r) ((pooled S r).lasting n corrupt asked) fun pk k u => by
  show NoDraw (ite ..); split_ifs
  exacts [plain .., trivial]
abbrev Below := Hash (Two R (probed (poolValues S n r plain corrupt asked) true).Reply) (S.PK × X) S.In
/-- The game on hashed inputs from an oracle of inputs. Each request and check goes on at the input in the row at x. The log tells
open entries, and b stands for the leak of a refusal, which does not occur. -/
def fromInputs (b : S.Leak) : Code (Fin n → S.PK) (Two (Hash R (S.PK × X) S.In) (probed (hashedValues S X n plain corrupt asked) true).Reply)
    (Option ((Fin n × X) × S.Out)) (Fin n → S.PK) (Samples.Both (Below S X n r plain corrupt asked) X (Fin n → S.In))
    (Option ((Fin n × S.In) × S.Out)) :=
  let T := probed (poolValues S n r plain corrupt asked) true
  let H := (inner S X).system ((inner S X).lasting n corrupt asked)
  let at' (e : Fin n × X) : Prog _ (Samples.Both (Below S X n r plain corrupt asked) X (Fin n → S.In)) (Fin n × S.In) :=
    (fun y => (e.1, y e.1)) <$> call (Sum.inr e.2)
  let ask (c : T.Ask) : Prog _ (Samples.Both (Below S X n r plain corrupt asked) X (Fin n → S.In)) (T.Reply c) :=
    left (left (right (call c)))
  ⟨(Fin n → S.PK) × List (H.Act × Bool), fun k => pure (k, k, []), fun
    | .inl (.inl x), s => (·, s) <$> left (left (left (call x)))
    | .inl (.inr z), s => (·, s) <$> (holder s.1 z.1).elim (left (right (call (R := fun _ => S.In) z))) fun i => Prod.snd <$> at' (i, z.2)
    | .inr (.output e), s => (·, s) <$> do ask (.output (← at' e))
    | .inr (.act (.prove i x a)), s => do
      let y ← ask (.act (.prove i (← at' (i, x)).2 a)); let y := (y.1, y.2.getD b)
      pure (y, s.1, (.prove i x a, H.done (.prove i x a) y) :: s.2)
    | .inr (.act (.corrupt i)), s => (fun y => (y, s.1, (.corrupt i, H.done (.corrupt i) y) :: s.2)) <$> ask (.act (.corrupt i))
    | .inr (.peek (.inl (.inr e))), s => (·, s) <$> do ask (.peek (.inl (.inr (← at' e))))
    | .inr (.peek (.inr g)), s => (·, s) <$> do
      (· && decide (g.1 ∨ System.Opened s.2 g.2.1)) <$> ask (.peek (.inr (true, ← at' g.2.1, g.2.2))),
    fun g _ => g.elim (pure none) fun g => (fun e => some (e, g.2)) <$> at' g.1⟩
end Pool
/-- **Part (e):** Adv_chk ≤ Adv_pool(r) + 12 t²/r + O(t³/|U|), for t = q + h + 1 hashes, requests
and checks, with corruptions or none. -/
def Pool : Prop := ∀ (Q X : Type) (R : Q → Type) (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] [Fintype X] (n r : ℕ) plain corrupt
  asked b (E : Env Q R) m q d h, let W := hashedValues S X n plain corrupt asked; let W' := poolValues S n r plain corrupt asked
  ∀ A : Attacker _ _ (Two (Hash R (S.PK × X) S.In) (probed W true).Reply) (Option ((Fin n × X) × S.Out)),
  Tabled E all → (∀ pk k u, Law.Plain all (S.eval pk k u) m) → A.Meets reading (Law.Plain (probed W true).mark · 1) q d h →
  q + h + 1 ≤ r → let t := q + h + 1
  let B := Samples.simulator (A.inside (fromInputs S X n r plain corrupt asked b)) t ((r - t) / (2 * t)) r none
  (probed W true).chance (world E _ (unif S.In)) (guesses W true) A.shadow ≤ (probed W' true).chance E (guesses W' true)
      (fun k => aside (fun _ => unif S.In) (B.shadow (fun i => (k i).1, fun j i => (k i).2 j))) + 12 * t ^ 2 / r +
    collisionBound (q + h) (d + h) (h + 1) (1 / Fintype.card S.In) +
    E.Pr ((fun k => ¬ Injective fun i => (k i).1) <$> each n fun _ => S.keygen) ∧
  B.Meets (fun c => !c matches .inl (.inl _)) (Law.Plain (Sum.elim (probed W' true).mark fun _ => true) · 1) q d h

/-! ## Remarks -/
section Target
variable (plain : ∀ pk k u, NoDraw (S.eval pk k u)) (corrupt asked : Bool) [NeZero n] [NeZero r]
abbrev ownValues := scheme.valued S (S.lasting n corrupt asked) plain
/-- The chance of finding the value at a user and an input that the challenger draws. -/
def target (E : Env Q R) (B : Fin n × S.In → (probed (ownValues S n plain corrupt asked) true).Player (Option ((Fin n × S.In) × S.Out))) : ℝ :=
  E.Pr do
    let e ← sample (unif (Fin n × S.In))
    ((probed _ true).game fun g s => (· ∧ g.map (·.1) = some e) <$> guesses (ownValues S n plain corrupt asked) true g s).run (B e) ()
/-- The reduction hides the target at a random place of the user's pool, and refuses inputs outside the pools. -/
def hide (B : (probed (poolValues S n r plain corrupt asked) true).Player α) (e : Fin n × S.In) :
    (probed (ownValues S n plain corrupt asked) true).Player α := fun k => do
  let T := probed (ownValues S n plain corrupt asked) true
  let u ← sample (unif (Fin n → Fin r → S.In)); let j ← sample (unif (Fin r)); let u := update u e.1 (update (u e.1) j e.2)
  (B fun i => (k i, u i)).via fun
    | .inl x => left (call x)
    | .inr (.output c) => if c.2 ∈ Set.range (u c.1) then right (call (R := T.Reply) (.output c)) else pure none
    | .inr (.act (.prove i x a)) => if x ∈ Set.range (u i) then
        (fun y => (y.1, some y.2)) <$> right (call (R := T.Reply) (.act (.prove i x a))) else pure (none, none)
    | .inr (.act (.corrupt i)) => right (call (R := T.Reply) (.act (.corrupt i)))
    | .inr (.peek (.inl (.inr c))) => if c.2 ∈ Set.range (u c.1) then right (call (R := T.Reply) (.peek (.inl (.inr c)))) else pure false
    | .inr (.peek (.inr g)) => if g.2.1.2 ∈ Set.range (u g.2.1.1) then right (call (R := T.Reply) (.peek (.inr g))) else pure false
end Target
/-- A scheme whose key is a table, and whose value is v₀ on the set T. -/
@[reducible] def soft (U V : Type) [Fintype U] [Fintype V] [Nonempty V] (T : Set U) (v₀ : V) : Scheme Empty Nothing :=
  { PK := Unit, In := U, Out := V, Proof := V, SK := U → V, Aux := Unit, Leak := Unit, keygen := ((), ·) <$> sample (unif _),
    eval := fun _ k u => pure (some (if u ∈ T then v₀ else k u)), verify := fun _ _ v => pure (some v),
    prove := fun _ k u _ => pure ((some (if u ∈ T then v₀ else k u), ()), k) }
/-- A target that the challenger draws costs a factor r for each user. The factor r is real: for one user and with no checks the soft scheme
is predictable at a drawn input with chance at most p + 1/|V|, and in a pool with chance 1 - (1 - p)^r. -/
def Targets : Prop := (∀ (Q : Type) (R : Q → Type) (S : Scheme Q R) [Fintype S.In] [Nonempty S.In] (n r : ℕ) [NeZero n] [NeZero r] plain
    corrupt asked (E : Env Q R) B, Tabled E all → let W := poolValues S n r plain corrupt asked
    (probed W true).chance E (guesses W true) B ≤ n * r * target S n plain corrupt asked E (hide S n r plain corrupt asked B)) ∧
  ∀ (U V : Type) [Fintype U] [Nonempty U] [Fintype V] [Nonempty V] (T : Set U) (v₀ : V) (r : ℕ), let S := soft U V T v₀
    let p := Core.mass (unif U) T; let W := poolValues S 1 r (fun _ _ _ => trivial) false false
    (∀ B, (∀ e k, Law.Calls (· matches .inr (.peek (.inr _))) (B e k) 0) →
      target S 1 (fun _ _ _ => trivial) false false .closed B ≤ p + 1 / Fintype.card V) ∧
    (probed W true).chance .closed (guesses W true) (fun k => pure (if h : ∃ j, (k 0).2 j ∈ T then some ((0, (k 0).2 h.choose), v₀)
      else none)) = 1 - (1 - p) ^ r
/-- At t = 2^128 the term 24 t²/r is 1/4 for r = 96 t², which is about 2^263. -/
def Sizes : Prop := let t : ℝ := 2 ^ 128; 24 * t ^ 2 / (96 * t ^ 2) = 1 / 4 ∧ 2 ^ 262 < 96 * t ^ 2 ∧ 96 * t ^ 2 < 2 ^ 263
end Vrf.Qrom.Normal
