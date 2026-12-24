import Vrf.Transparency.Statement.Hidden
import Vrf.Transparency.Statement.Agreement
import Vrf.Transparency.Statement.Known
/-! # Correctness: what the honest directories emit passes the audits

Any attacker makes the requests, and the oracles are any tables. A log lists calls with their answers, the newest first. -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core
section
variable {G X U Y Key Pub Z P K S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
/-- The log of the calls to the back. -/
abbrev Backlog (R : G → Type) (X U Y Key Pub : Type) (V : Z → Type) (P S : Type) (N : ℕ) :=
  Log (Back.Reply (X := X) (S := S) (N := N) (Hashes R X U V) Y Key Pub P)
/-- The statements with the proofs that were made, and `none` where the prover gave up. -/
def Backlog.proofs (l : Backlog R X U Y Key Pub V P S N) : List (S × Option P) :=
  l.filterMap fun | ⟨.prove σ .., π⟩ => some (σ, π) | _ => none
/-- Each statement is true, and its proof is one that the prover returns for a witness on the tables `z`. -/
def Proven {rel : S → Key × Key → Prop} (Γ : System rel V P K) (z : (x : Z) → V x) (l : List (S × Option P)) : Prop :=
  ∀ x ∈ l, ∃ w, rel x.1 w ∧ x.2 ∈ (fixed z (Γ.prove x.1 w)).support
/-- The statements whose proofs were made. -/
def statements (l : List (S × Option P)) : List S := (l.filter (·.2.isSome)).map (·.1)
end
/-- Each run on random oracles is a run on some tables. -/
def OnTables : Prop := ∀ (G X U Z α : Type) (R : G → Type) (V : Z → Type) νG (νX : X → PMF U) ν (p : Prog _ (Hashes R X U V) α),
  ∀ a ∈ ((world (.random νG) νX ν).law p).support, ∃ g, (∀ x, g (.inl (.inr x)) ∈ (νX x).support) ∧ a ∈ (fixed g p).support

/-! ## The anchored directory -/
namespace Anchored
open Alternating
variable {X Key S F Sh C Sd Z P α : Type} [Field F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
/-- The oracles as tables: the hashes `H`, the challenge `γ` of a rotation, and `z` for the proofs. -/
def tables (H : Hash X S F C Sd) (γ : Closing S F C (Option P × Option P) → (Fin 4 → F) × Sd) (z : (x : Z) → V x) :
    (q : All X S F C P Sd Z) → All.Ans X S F C P Sd V q
  | .inl (.inl (.inl (.inl t))) => H.seed t
  | .inl (.inl (.inl (.inr t))) => H.mask ⟨t.1.1, t.1.2, t.2⟩
  | .inl (.inl (.inr (.inl a))) => fun i => H.points a.1 a.2 i.succ
  | .inl (.inl (.inr (.inr a))) => γ a
  | .inl (.inr (.name x)) => .inl (H.name x)
  | .inl (.inr (.entry p y)) => .inr (H.points p y 0)
  | .inl (.inr (.mask s i)) => .inr (H.pad s i)
  | .inr x => z x
abbrev Calls (X Key S F Sh C P Sd : Type) [Field F] (V : Z → Type) (N : ℕ) :=
  Log (Call.Reply (X := X) (N := N) (All.Ans X S F C P Sd V) Key S F Sh C P)
/-- What an auditor gathers: the generations `0` to `n`, the records of each name, the newest first, the registrations whose
anchor check is still due, and the epoch of each entry with its name and of each generation with `none`. -/
structure View (X S F Sh C P : Type) where
  (n : ℕ) (g : ℕ → Gen S F Sh C (Option P × Option P)) (records : List (X × Placed S F C)) (due : List (ℕ × F))
  clock : List (ℕ × Option X)
/-- The view after the log, from the first public key `p`. At a rotation the old entries are put in the order of their labels. -/
def view (le : F → F → Bool) (b : Bool) (p : Pub S F) : Calls X Key S F Sh C P Sd V N → View X S F Sh C P
  | [] => ⟨0, fun _ => ⟨pk p, 0, [], id, 0, none, none⟩, [], [], [(0, none)]⟩
  | c :: l => let v := view le b p l; let g := v.g v.n; match c with
    | ⟨.put _ x₀ x₁ _ e, some a⟩ => let x := if b then x₁ else x₀
      ⟨v.n, Function.update v.g v.n { g with entries := g.entries ++ [a] }, (x, g.pk, a) :: v.records,
        if a.2.kind = .update then v.due else (v.n, a.1) :: v.due, (e, some x) :: v.clock⟩
    | ⟨.audit ys, some _⟩ => { v with due := v.due.filter fun d => ¬ (d.1 = v.n ∧ d.2 ∈ ys) }
    | ⟨.rotate e, some t⟩ => { v with
        n := v.n + 1, clock := (e, none) :: v.clock
        g := Function.update (Function.update v.g v.n { g with entries := g.entries.mergeSort fun a a' => le a.1 a'.1 }) (v.n + 1)
          ⟨pk t.1, e, t.2.1.map fun a => (a.1, a.2.1), fun y => ((t.2.1.find? (·.1 = y)).map (·.2.2)).getD 0,
            (t.2.2.2.1.getD · 0), t.2.2.1⟩ }
    | _ => v
def View.gens (v : View X S F Sh C P) : Fin (v.n + 1) → Gen S F Sh C (Option P × Option P) := fun i => v.g i
/-- Epochs do not fall, a generation starts a new epoch, and a name gets at most one entry an epoch. -/
def View.Timely (v : View X S F Sh C P) : Prop :=
  v.clock.Pairwise fun new old => old.1 ≤ new.1 ∧ (new.2 = none ∨ new.2 = old.2 → old.1 < new.1)
/-- The label at which a lookup ends, which has to be vacant. -/
def Answer.last (c : Cipher Key F Sh) (H : Hash X S F C Sd) (x : X) (p : Pk S F) : Answer Key S F C → F
  | .absent y => y | .present y d chain _ => (follow c H x p y d chain).2
/-- The run of Statement/Hidden.lean, which returns the first public key and the log of the attacker's calls. -/
def emits [Inhabited C] [NeZero N] (c : Cipher Key F Sh) (dig : Placed S F C → F) (le : F → F → Bool)
    (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
    (first : ℕ) (hidden : X → Prop) (b : Bool)
    (A : Attacker X Key S F Sh C P Sd V N) : Server X Key S F Sh C P Sd V N (Prop × Pub S F × Calls X Key S F Sh C P Sd V N) := do
  let p : Pub S F ← back' (.pub 0 (first ≤ 0))
  (fun r => (r.1.1, p, r.1.2)) <$> (record A []).serve (server c dig le cutA cut first hidden b) ⟨0, p, [], [], fun _ => [], false⟩
/-- **The anchored directory is correct.** `le` is a total preorder, and the shards hold exactly the rows. All statements are true,
and the proofs of knowledge that a challenge hashes are among the proofs. If all proofs are made and epochs are in order, then the
audits pass once no anchor check is due. A lookup in epoch `e`, after all entries up to `e` and before all later ones, gives the
true history, and it is accepted unless its last label holds an entry, which is a collision of labels. -/
def Correct : Prop := ∀ (X Key S F Sh C Sd Z P K : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Key] [Nonempty Key]
    [Fintype S] [Nonempty S] [Inhabited C] (V : Z → Type) (N : ℕ) [NeZero N] (c : Cipher Key F Sh) (Γ : System (c.rel (S := S)) V P K)
    (H : Hash X S F C Sd) γ z (le : F → F → Bool) cutA cut (first : ℕ) (hidden : X → Prop) (b : Bool)
    (A : Attacker X Key S F Sh C P Sd V N),
  let T := emits c H.digest le cutA cut first hidden b A
  Prod.fst <$> T = run c H.digest le cutA cut first hidden b A ∧
  (Setting F Sh → (∀ x y z, le x y → le y z → le x z) → (∀ x y, le x y || le y x) →
  (∀ l a, a ∈ l ↔ ∃ s ∈ cutA l, a ∈ s) → (∀ l a, a ∈ l ↔ ∃ s ∈ cut l, a ∈ s) →
  ∀ r ∈ (fixed (tables H γ z) ((labelling c.E).real Γ (record (sealed c T) []))).support,
  let proofs := Backlog.proofs r.2; let v := view le b r.1.2.1 r.1.2.2
  Proven Γ z proofs ∧ (∀ i : Fin v.n, pok H id (closing (v.gens i.castSucc) (v.gens i.succ)) ⊆ proofs) ∧
  ((∀ x ∈ proofs, x.2 ≠ none) → v.Timely →
    (v.due = [] → ∀ top, (∀ d ∈ v.clock, d.1 ≤ top) →
      H.Passes (statements proofs) v.gens (fun i => γ (closing (v.gens i.castSucc) (v.gens i.succ))) top) ∧
    ∀ l x a π e, (⟨.lookup x, some (a, π)⟩ :: l) <:+ r.1.2.2 → let u := view le b r.1.2.1 l
      (∀ d ∈ v.clock, d.1 ≤ e ↔ d ∈ u.clock) → ∃ j, j.val = u.n ∧ During v.gens j e ∧
      a.history c H x (v.gens j).pk = ((u.records.filter (·.1 = x)).map (·.2)).reverse ∧
      ((v.gens j).at e (a.last c H x (v.gens j).pk) = none → Accepts c H false (statements proofs) (v.gens j) e x a)))
/-- Each run on the oracles of Theorem 4 is a run on such tables. -/
def OnTables : Prop := ∀ (X S F C Sd Z P α : Type) [Field F] [Fintype F] [Fintype Sd] [Nonempty Sd] (V : Z → Type) ν
    (dig : Placed S F C → F) (p : Prog _ (All.Ans X S F C P Sd V) α), ∀ a ∈ ((world ν).law p).support,
  ∃ (H : Hash X S F C Sd) (γ : _) (z : _), H.digest = dig ∧ a ∈ (fixed (tables H γ z) p).support
end Anchored

/-! ## Rotatable permutations -/
namespace Agreement
open Merkle
variable {G X U Y Key Pub Pk D M Z P : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
abbrev Calls (R : G → Type) (X U Y Key Pub : Type) (V : Z → Type) (P : Type) (N : ℕ) :=
  Log (Call.Reply (X := X) (N := N) (Hashes R X U V) Y Key Pub P)
/-- The public key, and the inputs with their labels, after the log. -/
def view (b : Bool) (p : Pub) : Calls R X U Y Key Pub V P N → Pub × List (X × Y)
  | [] => (p, [])
  | c :: l => let v := view b p l; match c with
    | ⟨.insert x, some y⟩ => (v.1, v.2 ++ [(x, y)])
    | ⟨.challenge x₀ x₁, some y⟩ => (v.1, v.2 ++ [(if b then x₁ else x₀, y)])
    | ⟨.rotate, some t⟩ => (t.1, (v.2.map (·.1)).zip (t.2.1.map (·.2)))
    | _ => v
/-- The run of Statement/Privacy.lean, which also returns the first public key and the log of the attacker's calls. -/
def emits [NeZero N] (cut : List (Y × Y) → List (List (Y × Y))) (b : Bool) (A : Attacker R X U Y Key Pub V P N) :
    Front R X U Y Key Pub V P (Says U Y Pub) N ((Prop × Option (Fin N)) × Pub × Calls R X U Y Key Pub V P N) := do
  let p : Pub ← call (Back.pub 0 false)
  (fun r => ((r.1.1, r.2.first), p, r.1.2)) <$> (record A []).serve (front cut b) ⟨0, false, p, [], [], [], [], none⟩
/-- **The rotatable directory is correct.** Epoch `i` is the state after `i` calls, `val` gives the commitments to values, and
`strip` leaves out the hashes of a public key. All statements are true. If all proofs are made and the inputs in the directory
have different hashes, then the audit passes, and each lookup with the true path is accepted and shows the true leaf. -/
def Correct : Prop := ∀ (G X U Y Key Pub Pk D M Z P K : Type) (R : G → Type) (V : Z → Type) (N : ℕ) [NeZero N]
    (L : Labelling R U Y Key Pub) (Γ : System L.rel V P K) (cut : List (Y × Y) → List (List (Y × Y))) (b : Bool)
    (g : (q : (G ⊕ X) ⊕ Z) → Hashes R X U V q) (pub : Pk → Pub) (strip : Pub → Pk) (T : Tree Pk Y D M) (val : X → D)
    (A : Attacker R X U Y Key Pub V P N),
  let hash (x : X) : U := g (.inl (.inr x))
  Prod.fst <$> emits cut b A = run cut b A ∧
  ((∀ k p, (L.label k p).Injective) → T.Apart → (∀ l a, a ∈ l ↔ ∃ s ∈ cut l, a ∈ s) →
  (∀ j, ∀ k ∈ (fixed (fun x => g (.inl (.inl x))) (L.keygen j)).support, pub (strip k.2) = k.2) →
  ∀ r ∈ (fixed g (L.real Γ (record (emits cut b A) []))).support,
  let proofs := Backlog.proofs r.2; let calls := r.1.2.2.reverse
  let now i := view b r.1.2.1 (calls.take i).reverse
  let pk i := strip (now i).1; let leaves i := (now i).2.map fun e => (e.2, val e.1)
  Proven Γ (fun x => g (.inr x)) proofs ∧ ((∀ x ∈ proofs, x.2 ≠ none) → ((now calls.length).2.map fun e => hash e.1).Nodup →
    (∀ o : Run U Y Pub Pk D M P, o.pk = pk → o.leaves = leaves → (o.root = fun i => T.root (pk i) (leaves i)) →
      (o.rows = fun i => match calls[i]? with | some ⟨.rotate, some t⟩ => some t.2.1 | _ => none) → o.Audited pub T (statements proofs)) ∧
    ∀ i xs a, calls[i]? = some ⟨.lookup xs, some a⟩ → a.2.1.length = xs.length ∧ ∀ e ∈ xs.zip a.2.1,
      let π := T.path e.2 T.bits (leaves i)
      Looks pub T (statements proofs) (T.root (pk i) (leaves i)) (hash e.1) (pk i, π) ∧
      π.leaf = ((now i).2.find? fun f => hash f.1 = hash e.1).map fun f => val f.1))
end Agreement
end Vrf.Transparency
