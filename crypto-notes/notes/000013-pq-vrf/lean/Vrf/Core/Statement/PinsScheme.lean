import Vrf.Core.Statement.Pins
/-! # Programs that pin the games: honest keys, grades and links -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum

/-! ## Honest keys -/
/-- The key counts the proofs and leaks its count. Output and proof are input plus key, and each proof but 0 is accepted as its own
output. The prover refuses if the caller hands it `true`. -/
@[reducible] def counter : Scheme Empty Nothing :=
  { PK := Unit, In := ℕ, Out := ℕ, Proof := ℕ, SK := ℕ, Aux := Bool, Leak := ℕ, keygen := pure ((), 0),
    verify := fun _ _ p => pure (if p = 0 then none else some p), eval := fun _ k x => pure (some (x + k)),
    prove := fun _ k x a => pure ((if a then none else some (x + k), k), k + 1) }
/-- Two users. A proof for 2 shows input 1, and a thief learns the inputs above all that were proved. -/
abbrev two (corrupt asked : Bool) : counter.Users :=
  { n := 2, shows := fun x y => x = 2 ∧ y = 1, corrupt, asked, theft := fun S => {x | ∀ y ∈ S, y < x} }
/-- What proofs, refused proofs and corruption open. Outputs are those of the first key, and corruption shows the present one. -/
def Opens : Prop :=
  let w c a (l : List (counter.Act 2)) i x := let S := counter.system (two c a)
    S.chance .closed (S.predicts 1) (asks S (l.map .act) [((i, x), x)])
  w true false [.prove 0 3 false] 0 3 = 0 ∧ w true false [.prove 0 3 false] 1 3 = 1 ∧ w true false [.prove 0 3 false] 0 4 = 1 ∧
  w true false [.prove 0 2 false] 0 1 = 0 ∧ w true false [.prove 0 1 false] 0 2 = 1 ∧ w true false [.prove 0 3 true] 0 3 = 1 ∧
  w true true [.prove 0 3 true] 0 3 = 0 ∧ w true false [.corrupt 0] 0 3 = 0 ∧ w true false [.corrupt 0] 1 3 = 1 ∧
  w false false [.corrupt 0] 0 3 = 1 ∧ w true false [.prove 0 5 false, .corrupt 0] 0 3 = 1 ∧
  w true false [.prove 0 5 false, .corrupt 0] 0 7 = 0 ∧ w true false [.corrupt 0, .prove 0 5 false] 0 3 = 0 ∧
  w true false [.prove 1 5 false, .corrupt 0] 0 3 = 0 ∧
  ∀ c, let S := counter.system (two c false); S.real .closed (fun _ => do
    let p ← req S (.act (.prove 0 3 true)); let p' ← req S (.act (.prove 0 3 false)); let y ← req S (.output (0, 3))
    let k ← req S (.act (.corrupt 0)); let k' ← req S (.act (.corrupt 1))
    pure (p = (none, 0) ∧ p' = (some 4, 1) ∧ y = some 3 ∧ k = (if c then some 2 else none) ∧ k' = if c then some 0 else none)) = 1
def Honest : Prop :=
  let U := two true false
  let w {α : Type} (win : (counter.system U).Goal α) (l : List (counter.Act 2)) g :=
    (counter.system U).chance .closed win (asks _ (l.map .act) g)
  (counter.gapAt .closed 3 false = 0 ∧ counter.gapAt .closed 3 true = 1 ∧ counter.gapAt .closed 0 false = 1) ∧
  (let gaps := w (Scheme.gaps U fun l e => l.length ≤ 1 ∧ e.2 ≠ 8);
    gaps [] (0, 3, false) = 0 ∧ gaps [] (0, 3, true) = 1 ∧ gaps [.prove 0 1 false] (0, 3, false) = 1 ∧
    gaps [.prove 1 1 false] (0, 3, false) = 0 ∧ gaps [] (0, 8, true) = 0 ∧ gaps [.corrupt 0, .corrupt 0] (0, 3, true) = 0 ∧
    gaps [.corrupt 0] (0, 3, true) = 1) ∧
  (let errs := w (Scheme.errs U);
    errs [] (0, 3, false) = 0 ∧ errs [] (0, 3, true) = 0 ∧ errs [] (0, 0, false) = 1 ∧ errs [.prove 0 1 false] (0, 3, false) = 1) ∧
  (let lies := w (Scheme.lies U);
    lies [] (0, 3, 3) = 0 ∧ lies [] (0, 3, 0) = 0 ∧ lies [] (0, 3, 4) = 1 ∧ lies [.corrupt 0] (0, 3, 4) = 1 ∧
    lies [.prove 0 1 false] (0, 3, 3) = 0) ∧
  let mauls := w (Scheme.mauls U);
  mauls [] (0, 3, 3) = 1 ∧ mauls [] (0, 3, 0) = 0 ∧ mauls [.prove 0 3 false] (0, 3, 3) = 0 ∧ mauls [.prove 0 3 false] (0, 3, 4) = 1 ∧
    mauls [.prove 1 3 false] (0, 3, 3) = 1 ∧ mauls [.prove 0 3 false] (0, 4, 3) = 1 ∧ mauls [.corrupt 0] (0, 3, 3) = 0 ∧
    mauls [.corrupt 1] (0, 3, 3) = 1 ∧ mauls [.prove 0 2 false] (0, 1, 1) = 0 ∧
    let U : counter.Users := { U with shows := Eq }
    (counter.system U).chance .closed (Scheme.mauls U) (asks _ [.act (.prove 0 3 false)] (0, 3, 4)) = 1

/-! ## Grades -/
/-- One key and one proof, with the outputs `y` and the verdicts `v`. -/
@[reducible] def plain {X Y : Type} (y v : X → Option Y) : Scheme Empty Nothing :=
  { byTable fun (_ : Unit) x (_ : Unit) => v x with
    SK := Unit, Aux := Unit, Leak := Unit, keygen := pure ((), ()), eval := fun _ _ x => pure (y x),
    prove := fun _ _ _ _ => pure ((some (), ()), ()) }
/-- At rates below 1 each clause of a grade must hold outright, and at the rate 1 the clauses on honest keys lapse. -/
def Limits : Prop := ∀ (X Y Z : Type) (y v : X → Option Y) (η δ : ℝ), 0 ≤ η → 0 ≤ δ →
  (∀ m, (plain y v).Gapped .closed (menu _ fun _ => m) δ ↔ (∀ x, (m x).card ≤ 1) ∧ (1 ≤ δ ∨ ∀ x, v x ≠ none ∧ v x = y x)) ∧
  ∀ (list : Y → Finset Z) m L, (plain y v).Listed .closed list (menu _ fun _ => m) η δ L ↔ Function.Injective list ∧
    (∀ x, (m x).card ≤ 1) ∧ (∀ x, ∀ u ∈ v x, (list u).card ≤ L) ∧ (1 ≤ η ∨ ∀ x, v x ≠ none ∧ v x = y x) ∧
    (1 ≤ δ ∨ ∀ x, ∃ u ∈ y x, (list u).card = 1)
/-- If the oracle's bit is set, both outputs are accepted, and else none. -/
@[reducible] def gate : Scheme Unit fun _ => Bool :=
  { PK := Unit, In := Unit, Out := Bool, Proof := Bool, SK := Unit, Aux := Bool, Leak := Unit, keygen := pure ((), ()),
    verify := fun _ _ p => (fun u => if u then some p else none) <$> call (), eval := fun _ _ _ => pure none,
    prove := fun _ _ _ a => pure ((some a, ()), ()) }
def gated : gate.Menu Bool := ⟨fun _ _ => (fun u => if u then .univ else ∅) <$> call (), fun _ _ _ => trivial⟩
/-- `Counted` asks for a stateless prover and a local menu. The menu `gated` has mean size 1. An owner finds one output on average with two
tries, and one half with one try or a repeated try. -/
def Counts : Prop := (¬ counter.Stateless ∧ gate.Stateless ∧ ∀ (Q : Type) (R : Q → Type) (S : Scheme Q R) ν M inner l s ε,
    S.Counted ν M inner l s ε → S.Stateless ∧ Function.Injective (Function.uncurry inner) ∧ M.Local inner) ∧ ∀ s ε : ℝ,
  let C l := gate.Counted (fun _ => bit) gated (fun _ _ => ()) l s ε
  (C [false, true] ↔ 0 < s ∧ s ≤ 1 ∧ 1 ≤ (1 + ε) * s) ∧ ∀ l ∈ [[true], [true, true]], C l ↔ 0 < s ∧ s ≤ 1 / 2 ∧ 1 ≤ (1 + ε) * s
/-- A menu that reads the inner hash of another input is not local, and its mean size is taken at the worst table. -/
def Locals : Prop := let S : Verifier Bool fun _ => Bool := ⟨Unit, Bool, Bool, Unit, fun _ _ _ => pure none⟩
  (∀ f : Bool → Bool, (⟨fun _ x => ({·}) <$> call (f x), fun _ _ _ => trivial⟩ : S.Menu Bool).Local (fun _ x => x) ↔ f = id) ∧
  ∀ s, (⟨fun _ x => (fun u => if u then .univ else ∅) <$> call (!x), fun _ _ _ => trivial⟩ : S.Menu Bool).Mean (fun _ x => x)
      (fun _ => bit) s ↔ 2 ≤ s

/-! ## Derived schemes, marks and measures -/
/-- Hashed forms read the outer hash at key, input and value, `via` answers calls by its routine, oracles and peeks alone are marked, and a
simulator that counts oracle calls is not still. -/
def Forms : Prop :=
  (∀ (g : (z : Empty ⊕ (Unit × ℕ) × ℕ) → Two Nothing (fun _ => ℕ) z) x p, let H v := g (.inr (((), x), v))
    fixed g ((counter.hashed ℕ).verify () x p) = .pure (if p = 0 then none else some (H p)) ∧
    fixed g ((counter.hashed ℕ).eval () p x) = .pure (some (H (x + p)))) ∧
  (∀ u p, (gate.via fun _ => (pure u : Closed Bool)).verify () () p = pure (if u then some p else none)) ∧
  (echo.checked.mark (.inl ()) ∧ echo.checked.mark (.inr (.peek ((), true))) ∧ ¬ echo.mark (.inr (.output ())) ∧
    ¬ toy.mark (.inr (.act 1)) ∧ echo.markTest (.inl ()) ∧ toy.markTest (.inr (.inl (.peek ()))) ∧ ¬ toy.markTest (.inr (.inr 1))) ∧
  (∀ f : ℕ → ℕ, let M : echo.Sim :=
      { τ := ℕ, Z := Empty, V := Nothing, ν := fun _ => .pure (), start := pure ((), 0), defined := fun _ _ => pure true,
        oracle := fun x t => (·, f t) <$> left (left (call x)), agrees := (·.elim), act := (·.elim), keeps := (·.elim) }
    ∀ k, M.Still (fun _ => bit) k ↔ f = id ∧ 1 ≤ k) ∧
  (∀ n (f : Bool → Bool → List ℕ), Short n (fun _ => (do pure (f (← call ()) (← sample bit)) : Prog Unit (fun _ => Bool) _)) ↔
    ∀ u v, (f u v).length ≤ n) ∧
  mass bit {true} = 1 / 2 ∧ ∀ ε, Spread bit ε ↔ 1 / 2 ≤ ε

/-! ## Designated verifiers -/
/-- A reply is good if it is `true`. Each proof but 0 is accepted as its own output, and the link closes at 0 and 9. The owner refuses the
request `false`, and an honest proof is the input, but 1 at the input 8. Keys and links count their uses, which matter at the inputs 4, 5
and 6. An honest verifier requests `r`, and an honest owner replies `c`. -/
@[reducible] def padWith (r c : Bool) : Tag Empty Nothing :=
  { PK := ℕ, SK := ℕ, In := ℕ, Out := ℕ, Proof := ℕ, Aux := Bool, Leak := ℕ, Told := ℕ, Req := Bool, Rep := Bool, Wait := Unit,
    VK := ℕ, Link := ℕ, keygen := pure (0, 0), eval := fun _ k x => pure (if x = 7 then none else some (x + k)),
    request := fun _ => pure (r, ()), reply := fun k r => pure ((if r then some (c, 0) else none, k), k + 1),
    check := fun _ r => pure (if r then some 0 else none, 5),
    prove := fun k l x a =>
        pure ((if a ∨ (x = 4 ∧ 0 < l) ∨ (x = 6 ∧ 1 < k) then none else some (if x = 8 then 1 else x), k + l), k + 1, l + 10),
    verify := fun v x p => pure ((if p = 0 ∨ (x = 5 ∧ 0 < v) then none else some p, 6), if p = 0 ∨ p = 9 then none else some (v + 1)) }
abbrev pad := padWith true true
/-- The hashed tag reads the outer hash at the key of the link. -/
def HashedTag : Prop := ∀ (g : (z : Empty ⊕ (ℕ × ℕ) × ℕ) → Two Nothing (fun _ => ℕ) z) k x,
  fixed g ((pad.hashed ℕ).verify (k, 0) x 1) = .pure ((some (g (.inr ((k, x), 1))), 6), some (k, 1)) ∧
  fixed g ((pad.hashed ℕ).verify (k, 0) x 0) = .pure ((none, 6), none) ∧ fixed g ((pad.hashed ℕ).request k) = .pure (true, k, ())
def moves (l : List pad.Move) : pad.Owner := fun _ => makes (l.map .inr) ()
def Links : Prop :=
  let forks l := pad.forks .closed (moves l); let one : List pad.Move := [.«open» 1, .reply 0 true]
  (forks (one ++ [.claim 0 3 1, .claim 0 3 2]) = 1 ∧ forks (one ++ [.claim 0 3 1, .claim 0 3 1]) = 0 ∧
    forks (one ++ [.claim 0 3 1, .claim 0 4 2]) = 0 ∧ forks (one ++ [.«open» 1, .reply 1 true, .claim 0 3 1, .claim 1 3 2]) = 1 ∧
    forks (one ++ [.«open» 2, .reply 1 true, .claim 0 3 1, .claim 1 3 2]) = 0 ∧ forks [.«open» 1, .claim 0 3 1, .claim 0 3 2] = 0 ∧
    forks [.«open» 1, .reply 0 false, .reply 0 true, .claim 0 3 1, .claim 0 3 2] = 0 ∧
    forks (one ++ [.reply 0 false, .claim 0 3 1, .claim 0 3 2]) = 1 ∧ forks (one ++ [.claim 0 3 0, .claim 0 3 1, .claim 0 3 2]) = 0 ∧
    forks (one ++ [.claim 0 3 9, .claim 0 3 2]) = 0 ∧ forks (one ++ [.claim 0 3 2, .claim 0 3 9]) = 1 ∧
    forks (one ++ [.claim 0 5 1, .claim 0 5 2]) = 0) ∧
  (let wrong l := pad.wrong .closed (truth fun k x => if x = 7 then none else some (k + x)) (moves (one ++ l));
    wrong [.claim 0 3 4] = 0 ∧ wrong [.claim 0 3 5, .claim 0 3 4] = 1 ∧ wrong [.claim 0 3 0] = 0 ∧ wrong [.claim 0 7 8] = 1) ∧
  (let hits l := pad.hits .closed (fun k x => {k + x}) (moves (one ++ l));
    hits [.claim 0 3 4, .claim 0 3 5] = 1 ∧ hits [.claim 0 3 5] = 0 ∧ hits [.claim 1 3 4] = 0) ∧
  -- The owner sees the request, each verdict, what the verifier leaks and whether the link lives.
  pad.hits .closed (fun _ _ => .univ) (fun _ => do
    let r ← right (call (.«open» 1)); let a ← right (call (.reply 0 true)); let b ← right (call (.claim 0 3 0))
    let c ← right (call (.claim 0 3 4))
    if r = true ∧ a = some (true, 5) ∧ b = some ((none, 6), false) ∧ c = none then
      moves [.«open» 1, .reply 1 true, .claim 1 3 4] () else pure ()) = 1
def Owners : Prop :=
  (let gap (l : List ℕ) := pad.gapAt .closed (l.map (·, false));
    gap [] = 0 ∧ gap [1, 2] = 0 ∧ gap [1, 0] = 1 ∧ gap [7] = 1 ∧ gap [8] = 1 ∧ gap [1, 9] = 0 ∧ gap [9, 1] = 1 ∧
    gap [4] = 0 ∧ gap [1, 4] = 1 ∧ gap [5] = 0 ∧ gap [1, 5] = 1 ∧ gap [6] = 0 ∧ gap [1, 6] = 1 ∧ pad.gapAt .closed [(1, true)] = 1 ∧
    (padWith false true).gapAt .closed [] = 1 ∧ (padWith true false).gapAt .closed [] = 1) ∧
  (let w a (l : List (pad.Act 2)) i := let S := pad.system 2 a; S.chance .closed (S.predicts 1) (asks S (l.map .act) [((i, 3), 3)]);
    w false [.reply 0 true] 0 = 1 ∧ w false [.reply 0 true, .prove 0 0 3 false] 0 = 0 ∧ w false [.reply 0 true, .prove 0 0 3 false] 1 = 1 ∧
    w false [.reply 0 true, .prove 0 0 4 false] 0 = 1 ∧ w false [.reply 0 true, .prove 0 0 3 true] 0 = 1 ∧
    w true [.reply 0 true, .prove 0 0 3 true] 0 = 0 ∧ w false [.reply 0 false, .prove 0 0 3 false] 0 = 1 ∧
    w false [.reply 1 true, .prove 0 0 3 false] 0 = 1) ∧
  let S := pad.system 2; S.real .closed (fun _ => do
    let a ← req S (.act (.reply 0 false)); let b ← req S (.act (.reply 0 true)); let c ← req S (.act (.prove 0 0 3 false))
    let d ← req S (.act (.prove 0 0 3 false)); let e ← req S (.act (.prove 0 1 3 false))
    pure (a = (none, 0) ∧ b = (some true, 1) ∧ c = some (some 3, 2) ∧ d = some (some 3, 13) ∧ e = none)) = 1
end Vrf.Core.Pins
