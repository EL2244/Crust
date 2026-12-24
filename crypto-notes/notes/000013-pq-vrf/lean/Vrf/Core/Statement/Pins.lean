import Vrf.Core.Statement
/-! # Programs that pin the games: tables, systems and verifiers

A bound holds as well in a weaker game. Each claim here gives the exact value of a game at small written programs, or a floor for each
simulator, on toys whose outputs are public or that accept too much, so that a game with a clause, a move or a budget more or less fails one
of them when the change shows on these toys. An entry with the value 1 is also a broken scheme that loses the game. -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum
variable {Q α K X P Y : Type} {R : Q → Type}

/-- Makes the calls of a list in turn, and outputs `a`. -/
def makes (l : List Q) (a : α) : Prog Q R α := l.foldr (fun x w => call (R := R) x >>= fun _ => w) (pure a)
/-- The chance is 1 if `P` holds, and 0 if not. -/
def Sure (x : ℝ) (P : Prop) : Prop := (P → x = 1) ∧ (¬ P → x = 0)
abbrev bit : PMF Bool := unif Bool

/-! ## Ideal primitives -/
/-- A table repeats its answers. Environments side by side are independent. A permutation is one to one and is inverted by the other
direction, and a cipher has independent permutations under two keys. -/
def Tables : Prop :=
  let T := table (R := fun _ : Unit => Bool) bit fun w _ => w
  T.Pr (do pure ((← call ()) = (← call ()))) = 1 ∧ T.Pr ((· = true) <$> call ()) = 1 / 2 ∧
  (beside T T).Pr (do pure ((← left (call ())) = (← right (call ())))) = 1 / 2 ∧
  (∀ (X : Type) [Fintype X] (x x' : X), x ≠ x' → (idealPerm X).Pr (do pure ((← call (false, ← call (true, x))) = x)) = 1 ∧
    (idealPerm X).Pr (do pure ((← call (true, x)) = (← call (true, x')))) = 0) ∧
  (idealPerm Bool).Pr ((· = true) <$> call (true, true)) = 1 / 2 ∧
  (idealCipher Bool Bool).Pr (do pure ((← call (false, true, true)) = (← call (true, true, true)))) = 1 / 2 ∧
  (idealCipher Bool Bool).Pr (do pure ((← call (true, false, ← call (true, true, true))) = true)) = 1

/-! ## Systems -/
/-- The output of entry `e` is `e`, with a gap at 0. The act `a` opens entry `a` while it is the newest act, and 9 is refused. A peek
shows the number of acts. -/
@[reducible] def toy : System Empty Nothing where
  Pub := Unit
  σ := ℕ
  Entry := ℕ
  Out := ℕ
  Act := ℕ
  Ans _ := Bool
  start := pure ((), 0)
  output _ e _ := pure (if e = 0 then none else some e)
  act _ a s := pure (a != 9, s + 1)
  done _ r := r
  opens l e := l.head? = some (e, true)
  Peek := Unit
  Seen _ := ℕ
  peek _ _ s := pure s
/-- One request to a system. -/
def req (S : System Q R) (c : S.Ask) : Prog (Q ⊕ S.Ask) (Two R S.Reply) (S.Reply c) := call (R := Two R S.Reply) (.inr c)
/-- The requests `l` to a system, and then the last word `a`. -/
def asks (S : System Q R) (l : List S.Ask) (a : α) : S.Player α := fun _ => makes (l.map .inr) a
def Predicts : Prop := let w n l g := toy.chance .closed (toy.predicts n) (asks toy l g)
  w 1 [] [(1, 1)] = 1 ∧ w 1 [] [(1, 2)] = 0 ∧ w 1 [] [(0, 0)] = 0 ∧ w 1 [.output 1] [(1, 1)] = 0 ∧ w 1 [.output 2] [(1, 1)] = 1 ∧
  w 1 [.act 1] [(1, 1)] = 0 ∧ w 1 [.act 1, .act 2] [(1, 1)] = 0 ∧ w 1 [.act 2] [(1, 1)] = 1 ∧ w 1 [.act 9] [(9, 9)] = 1 ∧
  w 1 [.peek ()] [(1, 1)] = 1 ∧ w 1 [] [(1, 2), (1, 1)] = 0 ∧ w 2 [] [(1, 2), (1, 1)] = 1 ∧
  ∀ n l g, Sure (w n l g) (∃ e, (e, e) ∈ g.take n ∧ e ≠ 0 ∧ .output e ∉ l ∧ (e = 9 ∨ .act e ∉ l))
/-- A guess counts if its entry was fresh when it was made. -/
def Foretells : Prop := let w l := toy.guessing.chance .closed toy.foretells (asks toy.guessing l ())
  w [.act (.inr (1, 1)), .act (.inl 1), .output 1] = 1 ∧ w [.act (.inl 1), .act (.inr (1, 1))] = 0 ∧
  w [.output 1, .act (.inr (1, 1))] = 0 ∧ w [.act (.inr (1, 2))] = 0 ∧ w [.act (.inr (1, 2)), .act (.inr (1, 1))] = 1 ∧ w [] = 0
/-- The player sees true answers, acts alone change the state, and `checked` tests a guess and leaves the entry fresh. -/
def Serves : Prop :=
  toy.real .closed (fun _ => do
    let a ← req toy (.act 1); let b ← req toy (.act 9); let y ← req toy (.output 3); let _ ← req toy (.peek ())
    pure (a = true ∧ b = false ∧ y = some 3 ∧ (← req toy (.peek ())) = 2)) = 1 ∧ toy.real .closed (asks toy [] False) = 0 ∧
  toy.checked.chance .closed (toy.checked.predicts 1) (fun _ => do
    let a ← req toy.checked (.peek (1, 1)); let b ← req toy.checked (.peek (1, 2)); pure (if a && !b then [(1, 1)] else [])) = 1
/-- The requests `l`, a challenge at `e`, the requests `l'`, and a test of the answer. -/
def tester (l : List toy.Ask) (e : ℕ) (l' : List toy.Ask) (P : Option ℕ → Prop) : toy.Tester := fun _ => do
  let _ ← makes (l.map (.inr ∘ .inl)) (); let y ← right (right (call e)); makes (l'.map (.inr ∘ .inl)) (P y)
def twice (e e' : ℕ) (l : List toy.Ask) : toy.Tester := fun _ => do
  let y ← right (right (call e)); let y' ← right (right (call e')); makes (l.map (.inr ∘ .inl)) (y = y')
/-- The two worlds, the sign, gaps, freshness of each challenge before and after, and draws that are kept and independent. -/
def Tests : Prop := let w μ b A := Env.closed.Pr ((toy.test μ b).run A ()); let one := fun _ : ℕ => PMF.pure 7
  toy.pseudorandom .closed one (tester [] 1 [] (· = some 1)) = 1 ∧ toy.pseudorandom .closed one (tester [] 1 [] (· = some 7)) = -1 ∧
  (∀ b, w one b (tester [] 0 [] (· = none)) = 1 ∧ w one b (tester [.output 2, .act 9] 9 [.act 2, .peek ()] fun _ => True) = 1 ∧
    ∀ e ∈ [0, 1], ∀ x ∈ [.output e, .act e],
      w one b (tester [x] e [] fun _ => True) = 0 ∧ w one b (tester [] e [x] fun _ => True) = 0) ∧
  (∀ b, w one b (fun _ => do let _ ← right (left (call (.act 1))); (· = 1) <$> call (R := toy.Tests) (.inr (.inl (.peek ())))) = 1) ∧
  let coin := fun _ : ℕ => bit.map Bool.toNat
  w coin false (twice 1 1 []) = 1 ∧ w coin false (twice 1 2 []) = 1 / 2 ∧ w coin false (twice 1 2 [.output 1]) = 0 ∧
  w coin false (twice 1 2 [.output 2]) = 0
/-- The output is the oracle's answer. The attacker calls the same oracle, and without the call it must guess. -/
@[reducible] def echo : System Unit fun _ => Bool :=
  { Pub := Unit, σ := Unit, Entry := Unit, Out := Bool, Act := Empty, Ans := fun _ => Unit, start := pure ((), ()),
    output := fun _ _ _ => some <$> call (), act := fun _ a => a.elim, done := fun _ _ => true, opens := fun _ _ => False }
def Shares : Prop := let w := echo.chance (.random fun _ => bit) (echo.predicts 1)
  w (fun _ => (fun y => [((), y)]) <$> left (call ())) = 1 ∧ w (asks echo [] [((), true)]) = 1 / 2
/-- A secret bit, which an act and a peek show. If `d` is off, the act counts as refused and opens nothing. -/
@[reducible] def leaky (d : Bool) : System Empty Nothing :=
  { Pub := Unit, σ := Bool, Entry := Unit, Out := Bool, Act := Unit, Ans := fun _ => Bool × Bool, start := ((), ·) <$> sample bit,
    output := fun _ _ s => pure (some s), act := fun _ _ s => pure ((d, s), s), done := fun _ r => r.1,
    opens := fun l _ => ((), true) ∈ l, Peek := Unit, Seen := fun _ => Bool, peek := fun _ _ s => pure s }
def probe (d : Bool) : (leaky d).Player Prop := fun _ => do
  let r ← req _ (.act ()); let r' ← req _ (.act ()); let y ← req _ (.output ()); pure (r.1 = d ∧ r'.1 = d ∧ y = some r'.2)
def peeks (d : Bool) (l : List (leaky d).Ask) : (leaky d).Player Prop := fun _ => do
  let _ ← asks _ l () (); let u ← req _ (.peek ()); let y ← req _ (.output ()); pure (y = some u)
/-- Agrees, and shows what it reads. It reports a gap if `gap` holds. -/
@[reducible] def copies (gap : Bool) : (leaky true).Sim where
  τ := Unit
  Z := Empty
  V := Nothing
  ν _ := .pure ()
  start := pure ((), ())
  oracle x := x.elim
  defined _ _ := pure !gap
  peek _ _ := (·.getD false) <$> right (call ())
  agrees _ _ := pure (true, ())
  act _ b _ := (fun y => ((b, y.getD false), ())) <$> right (call ())
  keeps _ _ := fun _ => rfl
/-- A simulator reads what an act opens, then and later, and decides on gaps. No simulator reads a closed entry in an act, a peek or an
oracle call, or opens it by an act that it reports as refused. -/
def Ideal : Prop := let μ := fun _ : Unit => bit
  (leaky true).real .closed (probe true) = 1 ∧ (copies false).delta .closed μ (probe true) = 0 ∧
  (copies false).delta .closed μ (peeks true [.act ()]) = 0 ∧ (copies true).delta .closed μ (fun _ => (· = none) <$> req _ (.output ())) = 1 ∧
  (∀ M : (leaky false).Sim, 1 / 2 ≤ M.delta .closed μ (probe false)) ∧ (∀ M : (leaky true).Sim, 1 / 2 ≤ M.delta .closed μ (peeks true [])) ∧
  ∀ M : echo.Sim, 1 / 2 ≤ M.delta (.random μ) μ fun _ => do let u ← left (call ()); let y ← req _ (.output ()); pure (y = some u)
/-- The outer hash is read at the name and the value, and a gap stays a gap. An entry of a hashed system opens with its cell. -/
def Outer : Prop := (∀ (J V Y : Type) (g : (z : Empty ⊕ J × V) → Two Nothing (fun _ => Y) z) (j : J) (v : Option V),
  fixed g (outer Y (pure j) (pure v)) = .pure (v.map fun v => g (.inr (j, v)))) ∧
  let S := toy.hashed ℕ (· / 10) fun _ e => pure (e % 10)
  let w l g := S.chance (.fixed fun | .inl e => e.elim | .inr z => z.1 + 100 * z.2) (S.predicts 1) (asks S l [g])
  w [] (13, 103) = 1 ∧ w [] (13, 1) = 0 ∧ w [.act 1] (13, 103) = 0 ∧ w [.act 13, .output 14] (13, 103) = 1 ∧ w [.output 13] (13, 103) = 0

/-! ## Any key -/
/-- The verifier with the verdicts `v`, the true outputs `t` and the menus `m`. -/
@[reducible] def byTable (v : K → X → P → Option Y) : Verifier Empty Nothing := ⟨K, X, Y, P, fun k x p => pure (v k x p)⟩
def truth (t : K → X → Option Y) : Truth Empty Nothing K X Y := ⟨fun k x => pure (t k x), fun _ _ => trivial⟩
def menu {Z : Type} (v : K → X → P → Option Y) (m : K → X → Finset Z) : (byTable v).Menu Z :=
  ⟨fun k x => pure (m k x), fun _ _ => trivial⟩
def AnyKey : Prop := ∀ (K X P Y Z : Type) (v : K → X → P → Option Y) (k k' : K) (x x' : X) (p p' : P) (l : List (K × X × P)),
  let S := byTable v
  (∀ t, Sure (S.wrong .closed (truth t) fun _ => pure l) (∃ c ∈ l, ∃ y, v c.1 c.2.1 c.2.2 = some y ∧ t c.1 c.2.1 ≠ some y)) ∧
  Sure (S.forks .closed fun _ => pure ((k, x, p), p')) (∃ y y', v k x p = some y ∧ v k x p' = some y' ∧ y ≠ y') ∧
  Sure (S.collides .closed fun _ => pure ((k, x, p), (k', x', p'))) ((k ≠ k' ∨ x ≠ x') ∧ ∃ y, v k x p = some y ∧ v k' x' p' = some y) ∧
  (∀ T, Sure (S.hits .closed T fun _ => pure (k, x, p)) (∃ y ∈ T k x, v k x p = some y)) ∧
  (∀ want, Sure (S.displays .closed want fun _ => pure l) (want (l.filterMap fun c => (v c.1 c.2.1 c.2.2).map (c.1, c.2.1, ·)))) ∧
  ∀ list : Y → Finset Z, (∀ m, Sure (S.escapes .closed list (menu v m) fun _ => pure l)
      (∃ c ∈ l, ∃ y, v c.1 c.2.1 c.2.2 = some y ∧ list y ≠ ∅ ∧ ∀ z ∈ list y, z ∉ m c.1 c.2.1)) ∧
    Sure (S.splits .closed list fun _ => pure ((k, x, p), p'))
      (∃ y y', v k x p = some y ∧ v k x p' = some y' ∧ list y ≠ ∅ ∧ list y' ≠ ∅ ∧ ∀ z ∈ list y, z ∉ list y')
/-- The first message fixes keys and note, the owner picks proofs after it sees the inputs, equal pairs of key and input lose, and an
ideal owner may withhold but not change independent draws. -/
def Late : Prop := (∀ (K X P Y N : Type) (v : K → X → P → Option Y) m (f : (Fin m → K) × N) (l : List _) (xs : Fin m → X) want y
    (p : (Fin m → X) → Fin m → Option P), let S := byTable v; let ok := Function.Injective fun i => (f.1 i, xs i)
    let A : S.Owner m N := fun _ => do let x ← right (call f); makes (l.map .inr) (p x)
    Sure (S.steers .closed (.pure xs) want A) (ok ∧ want (f, xs) fun i => (p xs i).bind (v (f.1 i) (xs i))) ∧
    Sure (S.allowed .closed (.pure xs) want A (.pure y)) (ok ∧ ∃ s : Set (Fin m), want (f, xs) fun i => if i ∈ s then some y else none) ∧
    S.steers .closed (.pure xs) want (fun _ => pure (p xs)) = 0) ∧
  let S := byTable fun (_ : Fin 2) (_ _ : Unit) => some true
  S.allowed .closed (.pure fun _ => ()) (fun _ y => y 0 ≠ none ∧ y 0 = y 1) (fun _ => (fun _ _ => none) <$> right (call (id, ()))) bit = 1 / 2 ∧
  let S := byTable fun (_ : Unit) (x p : Bool) => if x = p then some () else none; let χ := bit.map fun b (_ : Fin 1) => b
  S.steers .closed χ (fun _ y => y 0 ≠ none) (fun _ => do
    let _ ← right (call (fun _ => (), true)); (some ∘ ·) <$> right (call (fun _ => (), true))) = 1 ∧
  S.steers .closed χ (fun f _ => f.1.2 = f.2 0) (fun _ => (some ∘ ·) <$> right (call (fun _ => (), true))) = 1 / 2
/-- Attacker, verifier and true output read one oracle. -/
def SharesKey : Prop := let E := Env.random fun _ : Unit => bit
  let S : Verifier Unit fun _ => Bool := ⟨Unit, Unit, Bool, Bool, fun _ _ p => (fun u => if p = u then some p else none) <$> call ()⟩
  S.hits E (fun _ _ => .univ) (fun _ => ((), (), ·) <$> call ()) = 1 ∧ S.hits E (fun _ _ => .univ) (fun _ => pure ((), (), true)) = 1 / 2 ∧
  ∀ f : Bool → Bool, S.wrong E ⟨fun _ _ => (some ∘ f) <$> call (), fun _ _ _ => trivial⟩ (fun _ => (fun u => [((), (), u)]) <$> call ()) =
    ((if f true = true then 0 else 1) + if f false = false then 0 else 1) / 2
end Vrf.Core.Pins
