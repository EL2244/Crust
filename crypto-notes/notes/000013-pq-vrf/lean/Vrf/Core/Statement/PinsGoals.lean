import Vrf.Core.Statement.Pins
/-! # Pins for all schemes: honest users, derived schemes, and the goals and grades on schemes given by tables or a coin -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum Vrf.Core.Scheme

/-- Users draw their keys apart, and each request reads and changes its own user's keys alone. What is open, by recursion on the acts. -/
def Crowds : Prop := ∀ (Q : Type) (R : Q → Type) (S : Scheme Q R) (U : S.Users), let T := S.system U
  (T.start = do let k ← each U.n fun _ => S.keygen; pure (fun i => (k i).1, fun i => ((k i).2, (k i).2))) ∧
  (∀ pk k i x, T.output pk (i, x) k = S.eval (pk i) (k i).1 x ∧
    (∀ a, T.act pk (.prove i x a) k = do
      let (r, k') ← S.prove (pk i) (k i).2 x a; pure (r, fun j => if j = i then ((k i).1, k') else k j)) ∧
    T.act pk (.corrupt i) k = pure (if U.corrupt then some (k i).2 else none, k) ∧
    (∀ a r, T.done (.prove i x a) r ↔ r.1 ≠ none ∨ U.asked) ∧ ∀ r, T.done (.corrupt i) r ↔ r ≠ none) ∧
  ∀ j y, ¬ T.opens [] (j, y) ∧ ∀ l i b,
    (∀ x a, T.opens ((.prove i x a, b) :: l) (j, y) ↔ (b ∧ i = j ∧ (x = y ∨ U.shows x y)) ∨ T.opens l (j, y)) ∧
    (T.opens ((.corrupt i, b) :: l) (j, y) ↔ (b ∧ i = j ∧ y ∈ U.theft {x | ∃ a, (.prove i x a, true) ∈ l}) ∨ T.opens l (j, y))
/-- Lasting users show no other input and lose all inputs to a thief.
Unless it is said, there is no corruption and refusals open nothing. -/
def Lasting : Prop := ∀ (Q : Type) (R : Q → Type) (S : Scheme Q R) n c a,
  S.lasting n c a = ⟨n, fun _ _ => False, c, a, fun _ => .univ⟩ ∧ S.lasting n = S.lasting n false false ∧
  ∀ shows, ({ n, shows, corrupt := c } : S.Users) = ⟨n, shows, c, false, fun _ => .univ⟩
/-- True outputs and menus draw nothing. Derived forms keep key generation, prover and verifier, and hash key, input and each value. -/
def Kept : Prop := ∀ (Q Q' J V Y : Type) (R : Q → Type) (R' : Q' → Type) (S : Scheme Q R) pk k x a p,
  (∀ T : Truth Q R S.PK S.In V, NoDraw (T.at' pk x) ∧ (T.left (R' := R')).at' pk x = left (T.at' pk x) ∧
    (T.hashed Y).at' pk x = outer Y (pure (pk, x)) (T.at' pk x)) ∧ (∀ M : S.Menu Y, NoDraw (M.at' pk x)) ∧
  (∀ h : (x : Q) → Prog Q' R' (R x), let T := S.via h; T.keygen = S.keygen.via h ∧ T.eval pk k x = (S.eval pk k x).via h ∧
    T.prove pk k x a = (S.prove pk k x a).via h ∧ T.verify pk x p = (S.verify pk x p).via h) ∧
  (∀ name : S.PK → S.In → Prog Q R J, let T := S.hashedBy Y name; T.keygen = left S.keygen ∧ T.prove pk k x a = left (S.prove pk k x a) ∧
    T.eval pk k x = outer Y (name pk x) (S.eval pk k x) ∧ T.verify pk x p = outer Y (name pk x) (S.verify pk x p)) ∧
  ((S.hashed Y).verify pk x p = outer Y (pure (pk, x)) (S.verify pk x p) ∧ (S.hashed Y).toVerifier = S.toVerifier.hashed Y)

variable {K X Y P SK A L : Type}
/-- The scheme with keys drawn from `κ`, outputs `y`, verdicts `v` and prover `r`. It calls none
of its oracles, one bit for each key and input. -/
@[reducible] def tabled (κ : PMF (K × SK)) (y : K → SK → X → Option Y) (v : K → X → P → Option Y)
    (r : K → SK → X → A → (Option P × L) × SK) : Scheme (K × X) fun _ => Bool :=
  { PK := K, In := X, Out := Y, Proof := P, SK, Aux := A, Leak := L, keygen := sample κ, eval := fun pk k x => pure (y pk k x),
    verify := fun pk x p => pure (v pk x p), prove := fun pk k x a => pure (r pk k x a) }
/-- At each state, each goal on honest keys holds exactly under its stated condition. -/
def Goals : Prop := ∀ (K X Y P SK A L : Type) κ y v (r : K → SK → X → A → (Option P × L) × SK) (U : (tabled (Y := Y) κ y v r).Users)
    pk k l i x, let proof a := (r (pk i) (k i).2 x a).1.1; let good p := ∃ u, v (pk i) x p = some u ∧ y (pk i) (k i).1 x = some u
  (∀ due a, gaps U due (i, x, a) (pk, k, l) = pure (due l (i, x) ∧ ¬ ∃ p ∈ proof a, good p)) ∧
  (∀ a, errs U (i, x, a) (pk, k, l) = pure (∃ p ∈ proof a, ¬ good p)) ∧ ∀ p,
  lies U (i, x, p) (pk, k, l) = pure ((∃ u, v (pk i) x p = some u) ∧ ¬ good p) ∧
  mauls U (i, x, p) (pk, k, l) = pure ((∃ u, v (pk i) x p = some u) ∧ ∀ c ∈ l, match c with
    | ⟨.act (.prove j x' _), w⟩ => j = i → if x' = x then w.1 ≠ some p else w.1 ≠ none ∨ U.asked → ¬ U.shows x' x
    | ⟨.act (.corrupt j), w⟩ => j = i → w = none
    | _ => True)
/-- With any law of keys, the rates of the grades are masses of keys, and each limit holds at all keys, inputs, proofs and tries. -/
def Rates : Prop := ∀ (K X Y P SK A L Z : Type) κ (y : K → SK → X → Option Y) v (r : K → SK → X → A → (Option P × L) × SK) E,
  let S := tabled κ y v r; let bad x a := mass κ {k | ¬ ∃ p ∈ (r k.1 k.2 x a).1.1, ∃ u ∈ v k.1 x p, y k.1 k.2 x = some u}
  let M {Z : Type} (m : K → X → Finset Z) : S.Menu Z := ⟨fun k x => pure (m k x), fun _ _ => trivial⟩
  (∀ x a, S.gapAt E x a = bad x a) ∧ (S.Stateless ↔ ∀ pk k x a, (r pk k x a).2 = k) ∧
  (∀ m δ, S.Gapped E (M m) δ ↔ (∀ k x, (m k x).card ≤ 1) ∧ ∀ x a, bad x a ≤ δ) ∧
  (∀ (list : Y → Finset Z) m η δ n, S.Listed E list (M m) η δ n ↔ Function.Injective list ∧ (∀ k x, (m k x).card ≤ 1) ∧
    (∀ k x p, ∀ u ∈ v k x p, (list u).card ≤ n) ∧ (∀ x a, bad x a ≤ η) ∧
    ∀ x, A → mass κ {k | ¬ ∃ u ∈ y k.1 k.2 x, (list u).card = 1} ≤ δ) ∧
  ∀ l : List A, let found k x := (l.filterMap fun a => (r k.1 k.2 x a).1.1.bind (v k.1 x)).toFinset
    (∀ k x, S.finds l k x = pure (found k x)) ∧ ∀ ν m s ε, S.Counted ν (M m) Prod.mk l s ε ↔ 0 < s ∧ S.Stateless ∧
      (∀ k x, (m k x).card ≤ ENNReal.ofReal ((1 + ε) * s)) ∧ ∀ x, .ofReal s ≤ Common.mean κ fun k => (found k x).card
/-- A menu that reads the inner hash of another key is not local either, and a verdict shows all its candidates. -/
def Nearby : Prop := ∀ K X : Type, let S : Verifier (K × X) fun _ => Bool := ⟨K, X, ℕ, Unit, fun _ _ _ => pure none⟩
  (∀ f : K → X → K × X, (⟨fun k x => ({·}) <$> call (f k x), fun _ _ _ => trivial⟩ : S.Menu Bool).Local Prod.mk ↔ f = Prod.mk) ∧
  ∀ list : ℕ → Finset X, S.seen list none = ∅ ∧ ∀ y, S.seen list (some y) = list y
/-- The limits on menus, lists and state hold at all answers of the oracle and all draws. -/
def Paths : Prop := ∀ (m : Bool → Finset Bool) (v : Bool → Bool → Option Bool) (t : Bool → Bool → Bool → Bool) (list : Bool → Finset ℕ) n,
  let S : Scheme Unit fun _ => Bool :=
    { PK := Unit, In := Unit, Out := Bool, Proof := Unit, SK := Bool, Aux := Unit, Leak := Unit, keygen := pure ((), true),
      eval := fun _ _ _ => pure none, verify := fun _ _ _ => do pure (v (← call ()) (← sample bit)),
      prove := fun _ k _ _ => do pure ((none, ()), t k (← call ()) (← sample bit)) }
  ((⟨fun _ _ => m <$> call (), fun _ _ _ => trivial⟩ : S.Menu Bool).Single ↔ ∀ u, (m u).card ≤ 1) ∧
  (S.Lists list n ↔ ∀ u b, ∀ y ∈ v u b, (list y).card ≤ n) ∧ (S.Stateless ↔ ∀ k u b, t k u b = k)
/-- An ideal owner of any number of keys meets independent draws. -/
def Draws : Prop := ∀ (Q N : Type) (R : Q → Type) (S : Verifier Q R) E m (f : (Fin m → S.PK) × N) xs want μ,
  (Function.Injective fun i => (f.1 i, xs i)) → S.allowed E (.pure xs) want (fun _ => (fun _ _ => none) <$> right (call f)) μ =
    mass (each m fun _ => μ) {y | ∃ z, (∀ i, z i = none ∨ z i = some (y i)) ∧ want (f, xs) z}
/-- A coin decides the output at the input 0, whether there is a proof at 1, whether it is accepted at 2, and the verdict at 3. -/
@[reducible] def tossed : Scheme Empty Nothing :=
  { PK := Unit, In := ℕ, Out := Bool, Proof := Unit, SK := Unit, Aux := Unit, Leak := Unit, keygen := pure ((), ()),
    eval := fun _ _ x => if x = 0 then some <$> sample bit else pure (some true),
    prove := fun _ _ x _ => (fun b : Bool => ((if x = 1 ∧ b then none else some (), ()), ())) <$> sample bit,
    verify := fun _ x _ => (fun b : Bool => if x = 2 ∧ b then none else some (x != 3 || b)) <$> sample bit }
/-- The games on verifiers and on one user run an honest routine once for a claim: one that goes wrong on a coin loses half the time. -/
def Tosses : Prop := let V := tossed.toVerifier; let c (x : ℕ) : V.Claim := ((), x, ()); let U := tossed.lasting 1; let S := tossed.system U
  (V.wrong .closed ⟨fun _ _ => pure (some true), fun _ _ => trivial⟩ (fun _ => pure [c 3]) = 1 / 2 ∧
    V.forks .closed (fun _ => pure (c 3, ())) = 1 / 2 ∧
    V.collides .closed (fun _ => pure (c 2, c 4)) = 1 / 2 ∧ V.hits .closed (fun _ _ => .univ) (fun _ => pure (c 2)) = 1 / 2 ∧
    V.displays .closed (· ≠ []) (fun _ => pure [c 2]) = 1 / 2 ∧ V.splits .closed ({·}) (fun _ => pure (c 3, ())) = 1 / 2 ∧
    V.escapes .closed ({·}) ⟨fun _ _ => pure {true}, fun _ _ => trivial⟩ (fun _ => pure [c 3]) = 1 / 2 ∧
    V.steers .closed (.pure fun _ : Fin 1 => 2) (fun _ y => y 0 ≠ none)
      (fun _ => (fun _ _ => some ()) <$> right (call (fun _ => (), ()))) = 1 / 2) ∧
  (∀ x < 4, tossed.gapAt .closed x () = 1 / 2) ∧ (∀ x ∈ [0, 2, 3], S.chance .closed (errs U) (asks S [] (0, x, ())) = 1 / 2) ∧
  (∀ x ∈ [0, 3], S.chance .closed (lies U) (asks S [] (0, x, ())) = 1 / 2) ∧ S.chance .closed (mauls U) (asks S [] (0, 2, ())) = 1 / 2 ∧
  (∀ x ∈ [1, 2], Env.closed.Pr ((· = ∅) <$> tossed.finds [()] ((), ()) x) = 1 / 2) ∧
  S.chance .closed (S.predicts 1) (asks S [] [((0, 0), true)]) = 1 / 2 ∧
  S.guessing.chance .closed S.foretells (asks S.guessing [.act (.inr ((0, 0), true))] ()) = 1 / 2
end Vrf.Core.Pins
