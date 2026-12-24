import Vrf.Ring.Statement.Beside
import Vrf.Ring.Statement.CountsHonest
import Vrf.Core.Statement.Ring
/-! # The ring VRF in the shared games

The shared games name a ring by its list of keys, and give the attacker the outputs `H′(x, v)` where Theorem 1 gives it the
values. Part 3 then says that members can be replaced by random functions, with proofs made without knowing who proves. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
namespace Scheme
variable {W : Ideal.World} {K X M V α : Type} (S : Scheme W K X M V)

/-- The lists of keys that are rings (those of the right length, say), and the way a member finds its path. -/
structure Listed where
  ring : List V → Option S.T.Ring
  keys : ∀ l g, ring l = some g → ∀ v, v ∈ S.T.keys g ↔ v ∈ l
  path : List V → V → Calc W S.T.Path
  finds : ∀ ω l g v, ring l = some g → v ∈ l → (S.T.opens ((S.T.root g).val ω) ((path l v).val ω) v).val ω
/-- The public oracles, the proof system's hashes, and the outer hash `H′`. -/
abbrev Hashes (Y : Type) : (W.Z ⊕ S.Z) ⊕ X × V → Type := Two (Two W.R S.RZ) fun _ => Y
def out {Y : Type} (a : X × V) : Prog _ (S.Hashes Y) Y := call (R := S.Hashes Y) (.inr a)
variable {S} (L : S.Listed) (Y : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y]
/-- The ring VRF. A proof holds the value, and is empty if the list is no ring or the prover gave up. The shared games count a
request that was answered by an empty proof as carried out, as part 4 does when the prover gives up. -/
@[reducible] def Listed.vrf : Core.Ring _ (S.Hashes Y) where
  PK := V
  SK := K
  In := X
  Msg := M
  Out := Y
  Proof := Option (V × S.Pf)
  Aux := Unit
  Leak := Unit
  keygen := do let k ← sample (unif K); (·, k) <$> up (up (S.F k none).prog)
  eval k x := do let v ← up (up (S.F k (some x)).prog); some <$> S.out (x, v)
  prove k l x m _ := (fun π => (some π, ())) <$> (L.ring l).elim (pure none) fun g => up do
    let root ← up (S.T.root g).prog
    let pk ← up (S.F k none).prog
    let p ← up (L.path l pk).prog
    let v ← up (S.F k (some x)).prog
    Option.map (v, ·) <$> S.prove ⟨root, x, m, v⟩ k p
  verify l x m π := match L.ring l, π with
    | some g, some (v, π) => do
      let root ← up (up (S.T.root g).prog)
      if ← up (S.verify ⟨root, x, m, v⟩ π) then some <$> S.out (x, v) else pure none
    | _, _ => pure none
/-- All hashes are random oracles. -/
def hashes (S : Scheme W K X M V) : Env _ (S.Hashes Y) := Core.beside S.env (.random fun _ => unif Y)

/-- The proof system's hashes, as the simulator reaches them. -/
def below {Z' : Type} {R' : Z' → Type} (p : S.Base α) : Prog _ (Two (S.Hashes Y) R') α := up (up p)
/-- The simulator. It draws uniform public keys. It holds one uniform value for each pair of input and output, and when it
proves it programs `H′` at the input and the value, and simulates the proof. -/
def Listed.blind (U : ℕ) : (L.vrf Y).Blind U where
  τ := S.Γ.σ × List ((X × V) × Y)
  Z := X × Y
  V _ := V
  ν _ := unif V
  start := (·, S.Γ.start, []) <$> sample (unif (Fin U → V))
  oracle
    | .inl (.inl z), t => (·, t) <$> below Y (up (call z))
    | .inl (.inr z), t => (·, t) <$> (S.Γ.set t.1 z).elim (below Y (own (call z))) pure
    | .inr a, t => (·, t) <$> (t.2.find? (·.1 = a)).elim (up (S.out a)) fun e => pure e.2
  prove l x m _ y t := (L.ring l).elim (pure ((none, ()), t)) fun g => do
    let v : V ← call (R := Two (S.Hashes Y) fun _ : X × Y => V) (.inr (x, y))
    let root ← below Y (up (S.T.root g).prog)
    let c ← below Y (up (S.inst ⟨root, x, m, v⟩).prog)
    let r ← below Y (own (S.Γ.simulate (⟨root, x, m, v⟩, c) t.1))
    pure ((r.1.map (v, ·), ()), r.2, ((x, v), y) :: t.2)

variable {Y} {U : ℕ}
/-- The members of Theorem 1 answer a request of the shared game. -/
def Listed.relay (pk : Fin U → V) :
    (c : _ ⊕ ((L.vrf Y).system U false).Ask) → S.Forges U Y (Two (S.Hashes Y) ((L.vrf Y).system U false).Reply c)
  | .inl (.inl (.inl z)) => up (call (R := Ask.Reply S) (.world z))
  | .inl (.inl (.inr z)) => up (call (R := Ask.Reply S) (.hash z))
  | .inl (.inr a) => call (R := Two (Ask.Reply S) fun _ => Y) (.inr a)
  | .inr (.output e) => do
    let v : V ← up (call (R := Ask.Reply S) (.value e.1 e.2))
    some <$> call (R := Two (Ask.Reply S) fun _ => Y) (.inr (e.2, v))
  | .inr (.act (.prove i l x m _)) => if pk i ∈ l then (fun π => some (some π, ())) <$> (L.ring l).elim (pure none) fun g => up do
      let root ← S.base (up (S.T.root g).prog)
      let p ← S.base (up (L.path l (pk i)).prog)
      let r : Option (V × Option S.Pf) ← call (R := Ask.Reply S) (.prove i root p x m)
      pure (r.bind fun r => r.2.map (r.1, ·))
    else pure none
  | .inr (.act (.corrupt _)) => pure none
  | .inr (.peek p) => p.elim
/-- The reduction to part 3 holds the outer hash. -/
def Listed.toValues (A : ((L.vrf Y).system U false).Player α) : S.Attacker U α := fun pk =>
  aside (fun _ => unif Y) ((A pk).via (L.relay pk))
/-- Marks the calls of the outer hash. -/
def onOut {E : Type} : ((W.Z ⊕ S.Z) ⊕ X × V) ⊕ E → Bool | .inl (.inr _) => true | _ => false
/-- The first two errors of part 3, ε_zk + ε_prf. -/
def twoErrors (S : Scheme W K X M V) (A : S.Attacker U Prop) : ℝ := S.Γ.slack S.env (S.zkR A) + prf S.F (S.prfR A)

/-! ## The other games -/
/-- The true output of a string `pk`: `H′(x, F(k, x))` for a key `k` whose public key it is, found by search. -/
def truth (S : Scheme W K X M V) (Y : Type) (plain : ∀ k a, NoDraw (S.F k a).prog) : Core.Truth _ (S.Hashes Y) V X Y where
  at' pk x := do
    let l ← forEach Finset.univ.toList fun k => (k, ·) <$> up (up (S.F k none).prog)
    if h : ∃ k, (k, pk) ∈ l then do let v ← up (up (S.F h.choose (some x)).prog); some <$> S.out (x, v) else pure none
  plain pk x := by
    have F (k a) : NoDraw (up (up (S.F k a).prog) : Prog _ (S.Hashes Y) V) :=
      Hop.noDraw_via (Hop.noDraw_via (plain k a) fun _ _ => trivial) fun _ _ => trivial
    refine Hop.noDraw_bind ?_ fun l => ?_
    · induction (Finset.univ.toList : List K) with
      | nil => trivial
      | cons k l ih => exact Hop.noDraw_bind (Hop.noDraw_bind (F ..) fun _ => trivial) fun _ => Hop.noDraw_bind ih fun _ => trivial
    · split
      · exact Hop.noDraw_bind (F ..) fun _ _ => trivial
      · trivial
/-- A claim on a ring with a proof that is not empty. -/
def Listed.sub (c : (L.vrf Y).Claim) : Option S.Sub := (L.ring c.1).bind fun g => c.2.2.2.map fun p => ⟨g, c.2.1, c.2.2.1, p.1, p.2⟩
/-- An attacker with no honest party as an owner. -/
def Listed.toOwner (A : Unit → Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) : S.Owner Y Unit :=
  show Prog _ _ _ from List.filterMap L.sub <$> (A ()).via fun
    | .inl (.inl z) => S.act (.world z) | .inl (.inr z) => S.act (.hash z) | .inr a => S.act (.out a.1 a.2)
/-- A forger or a framer of the shared games as a forger of part 4. An empty claim becomes `d`. -/
def Listed.toForger (d : S.Forgery U) (A : ((L.vrf Y).system U false).Player (L.vrf Y).Claim) : S.Forger U Y := fun pk =>
  (fun c => (L.sub c).elim d fun u => .ring u.ring u.x u.m u.v u.π) <$> (A pk).via (L.relay pk)
def Listed.toFramer (d : S.Forgery U) (A : ((L.vrf Y).system U false).Player (Fin U × X × (L.vrf Y).Claim)) : S.Forger U Y :=
  fun pk => do
    let c ← (A pk).via (L.relay pk)
    (L.sub c.2.2).elim (pure d) fun u =>
      (fun root => .frame ⟨root, u.x, u.m, u.v⟩ u.π c.1 c.2.1) <$> up (S.base (up (S.T.root u.ring).prog))
/-- The last request, with the root and the member's path. A list that is no ring becomes `d`. -/
def Listed.toRequest (d : S.Request U) (A : ((L.vrf Y).system U false).Player (Fin U × List V × X × M × Unit)) :
    S.Attacker U (S.Request U) := fun pk => do
  let c ← L.toValues A pk
  (L.ring c.2.1).elim (pure d) fun g => do
    let root ← S.base (up (S.T.root g).prog)
    (c.1, root, ·, c.2.2.1, c.2.2.2.1) <$> S.base (up (L.path c.2.1 (pk c.1)).prog)
/-- Plays the whole real game, and returns the attacker's last word with the members' keys and the log. -/
def Listed.played (A : ((L.vrf Y).system U false).Player α) : Prog W.Z W.R (α × ((L.vrf Y).system U false).State) :=
  let c := ((L.vrf Y).system U false).game (α := α) fun _ _ => pure True
  aside S.ν (aside (fun _ => unif Y) (Quantum.Code.run ⟨c.σ, c.first, c.host, fun a s => pure (a, s)⟩ A ()))
/-- Two lists of keys with one root: the first, and one of the others. -/
def Listed.twins (B : Prog W.Z W.R (List V × List (List V))) : ℝ := W.Pr fun ω => do
  let r ← B
  pure (∃ l ∈ r.2, l ≠ r.1 ∧ ∃ g ∈ L.ring r.1, ∃ g' ∈ L.ring l, (S.T.root g).val ω = (S.T.root g').val ω)
/-- The claim's list, and those on which members were asked to prove. -/
def Listed.twinR (A : ((L.vrf Y).system U false).Player α) (list : α → List V) : Prog W.Z W.R (List V × List (List V)) :=
  (fun r => (list r.1, (Core.System.acts r.2.2.2).filterMap fun | (.prove _ l .., _) => some l | _ => none)) <$> L.played A
/-- Another member's key with the framed member's value. -/
def Listed.pairR (A : ((L.vrf Y).system U false).Player (Fin U × X × (L.vrf Y).Claim)) : Prog W.Z W.R (Option (Option X × K × K)) := do
  let r ← L.played A
  let k : Fin U → K := r.2.2.1
  let v ← each U fun j => (S.F (k j) (some r.1.2.1)).prog
  pure (((List.finRange U).find? fun j => k j ≠ k r.1.1 ∧ v j = v r.1.1).map fun j => (some r.1.2.1, k j, k r.1.1))
/-- The bound of part 4, with `q` calls of `H′`. -/
def forgeErrors (S : Scheme W K X M V) (A : S.Forger U Y) (q : ℕ) : ℝ :=
  S.Γ.slack S.env (S.zkR (S.judged A)) + S.Γ.simExt S.env (S.forgeExt A) + stray S.T (S.forgeStray A) + coll S.F (S.forgeColl A)
    + prf S.F (S.forgePrf A) + (q + 2) ^ 2 / (2 * Fintype.card Y) + U * Fintype.card K / Fintype.card V
end Scheme

/-- **Part 3 in the shared game,** with `q` calls of `H′` and `n` requests. The further terms are a guess at a value that was
not revealed, two members with one value on an input, and two members with one output. -/
def Blinds : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (L : S.Listed) (U : ℕ) (A : ((L.vrf Y).system U false).Player Prop) (q n : ℕ),
  (∀ pk, (A pk).Calls Scheme.onOut q) → (∀ pk, (A pk).Calls second n) →
  Core.Ring.Blind.delta (S.hashes Y) (L.blind Y U) (unif Y) A ≤
    max (S.twoErrors (L.toValues A)) (S.twoErrors (S.flip (L.toValues A))) + U * Fintype.card K / Fintype.card V
      + q * U / Fintype.card V + n * U / Fintype.card V + n * U / Fintype.card Y
/-- The reductions to parts 3 and 4 make the attacker's calls, and for each of its `n` requests one request, one call of `H′`, a
root and a path. -/
def SharedCounts : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
    (S : Scheme W K X M V) (L : S.Listed) (U : ℕ) (o : W.Z → Bool) (r t a h q n : ℕ) (d : S.Forgery U),
  (∀ g, (S.T.root g).prog.Calls o r) → (∀ l v, (L.path l v).prog.Calls o t) →
  let Fits {α : Type} (A : ((L.vrf Y).system U false).Player α) := ∀ pk,
    (A pk).Calls (fun | .inl (.inl (.inl z)) => o z | _ => false) a ∧ (A pk).Calls (· matches .inl (.inl (.inr _))) h ∧
    (A pk).Calls Scheme.onOut q ∧ (A pk).Calls second n
  (∀ (α : Type) (A : ((L.vrf Y).system U false).Player α), Fits A → (L.toValues A).Fits o (a + n * (r + t)) h n n) ∧
  (∀ A, Fits A → (L.toForger d A).Fits o (a + n * (r + t)) h n n (q + n)) ∧
  ∀ A, Fits A → (L.toFramer d A).Fits o (a + n * (r + t) + r) h n n (q + n)
/-- The other reductions. An owner hands in at most `m` proofs for rings of at most `c` keys. A reduction that plays the members
makes their keys and serves the `n` requests. -/
def PlayedCounts : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
    (S : Scheme W K X M V) (L : S.Listed) (U : ℕ) (o : W.Z → Bool) (f i w r t a h q n m c : ℕ),
  S.Costs o f i w r → (∀ l v, (L.path l v).prog.Calls o t) →
  (∀ A : Unit → Prog _ (S.Hashes Y) (List (L.vrf Y).Claim), (∀ l, ∀ g ∈ L.ring l, (S.T.keys g).length ≤ c) → Core.Short m A →
    (A ()).Calls (fun | .inl (.inl z) => o z | _ => false) a → (A ()).Calls (· matches .inl (.inr _)) h → (A ()).Calls second q →
    (L.toOwner A).Fits o a h q 0 m c) ∧
  let Fits {α : Type} (A : ((L.vrf Y).system U false).Player α) := ∀ pk,
    (A pk).Calls (fun | .inl (.inl (.inl z)) => o z | _ => false) a ∧ (A pk).Calls second n
  let N := U * f + a + n * (r + 2 * f + t + i + w)
  (∀ (α : Type) (A : ((L.vrf Y).system U false).Player α) list, Fits A → (L.twinR A list).Calls o N) ∧
  (∀ A, Fits A → (L.pairR A).Calls o (N + U * f)) ∧
  ∀ d (A : ((L.vrf Y).system U false).Player _) a', (L.toValues A).Fits o a' h n n → (L.toRequest d A).Fits o (a' + (r + t)) h n n
/-- **Part 1 in the shared games,** against the true output and by count. -/
def SharedUnique : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V]
    [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (L : S.Listed) (A : Unit → Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)),
  let B := L.toOwner A; let β := PMF.pure ()
  (∀ plain, (L.vrf Y).wrong (S.hashes Y) (S.truth Y plain) A ≤
    S.Γ.simExt S.env (S.extR β B) + stray S.T (S.strayR β B) + com (anyLabeller S.F) (S.comR β B)) ∧
  (L.vrf Y).exceeds (S.hashes Y) A ≤ S.Γ.simExt S.env (S.extR β B) + stray S.T (S.strayR β B) + coll S.F (S.collR β B)
/-- **Part 4 in the shared games,** where a statement names its list of keys and its maker. A forgery may also reuse a proof for
another list with the same root, and a frame the proof of another member with the same output. -/
def SharedForge : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (L : S.Listed) (U : ℕ) (d : S.Forgery U) (q n : ℕ),
  (∀ A, (∀ pk, (A pk).Calls Scheme.onOut q) → (∀ pk, (A pk).Calls second n) →
    ((L.vrf Y).system U false).chance (S.hashes Y) (L.vrf Y).forges A ≤
      S.forgeErrors (L.toForger d A) (q + n) + L.twins (L.twinR A (·.1))) ∧
  ∀ A, (∀ pk, (A pk).Calls Scheme.onOut q) → (∀ pk, (A pk).Calls second n) →
    ((L.vrf Y).system U false).chance (S.hashes Y) (L.vrf Y).frames A ≤
      S.forgeErrors (L.toFramer d A) (q + n) + L.twins (L.twinR A (·.2.2.1)) + coll S.F (L.pairR A)
        + (q + n + 2) ^ 2 / (2 * Fintype.card Y) + U ^ 2 / Fintype.card K
/-- **Correctness in the shared game,** for an attacker whose last list is a ring. -/
def SharedCorrect : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V]
    [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (L : S.Listed) (U : ℕ) (d : S.Request U)
    (A : ((L.vrf Y).system U false).Player (Fin U × List V × X × M × Unit)), (∀ pk, Leaves (fun c => (L.ring c.2.1).isSome) (A pk)) →
  ((L.vrf Y).system U false).chance (S.hashes Y) (L.vrf Y).gaps A ≤ S.Γ.incomplete S.env (S.gapR (L.toRequest d A))

end Vrf.Ring
