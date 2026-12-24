import Vrf.Transparency.Quantum.Statement.Tested
import Vrf.Transparency.Statement.Privacy
/-! # Theorem 2 against quantum queries, for any labelling and any proof system

The game is that of `Vrf.Transparency.Privacy`. All proofs are simulated in one step, those under stolen keys too. The simulator's
tests go to the keys that the reduction holds, or to the generation under test. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Labelling
variable {G X U Y Key Pub Z P K S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ}

/-- Any oracles for key generation, a table for the inputs, and the oracles `E₀` of the proofs. -/
def world (E : Env G R) (νX : X → PMF U) (E₀ : Env Z V) : Env ((G ⊕ X) ⊕ Z) (Hashes R X U V) :=
  beside (beside E (.random νX)) E₀

/-! ## One generation, with tests -/
/-- A distinguisher that may also ask whether a key is the generation's. -/
abbrev Prober (H : Type) (A : H → Type) (X Y Key Pub : Type) :=
  Prog (Tell H X ⊕ Key) (Two (Tell.Reply A Y Pub) fun _ => Bool)
/-- All calls but those for the public key and for labels may be made in superposition. -/
def Prober.oracle {H : Type} : Tell H X ⊕ Key → Bool | .inl .pub | .inl (.label _) => false | _ => true
variable (L : Labelling R U Y Key Pub)
/-- Generation `j`, with its key once it is made. -/
def realGen (j : ℕ) : (c : Tell ((G ⊕ X) ⊕ Z) X ⊕ Key) → Option (Key × Pub) →
    World (Pubs R X U) V (Two (Tell.Reply (Hashes R X U V) Y Pub) (fun _ => Bool) c × Option (Key × Pub))
  | .inl (.pass c), s => (·, s) <$> call c
  | .inl .pub, s => (fun k => (k.2, some k)) <$> left (left (L.key j s))
  | .inl (.label x), s => do
    let k ← left (left (L.key j s)); let u : U ← call (Sum.inl (Sum.inr x)); pure (L.label k.1 k.2 u, some k)
  | .inr k, s => pure (s.any (·.1 = k), s)
/-- An ideal generation, where all tests fail. -/
def idealGen (j : ℕ) : (c : Tell ((G ⊕ X) ⊕ Z) X ⊕ Key) → Option Pub × List (X × Y) →
    World (Pubs R X U) V (Two (Tell.Reply (Hashes R X U V) Y Pub) (fun _ => Bool) c × Option Pub × List (X × Y))
  | .inl (.pass c), s => (·, s) <$> call c
  | .inl .pub, s => (fun p => (p, some p, s.2)) <$> left (left (L.keyless j s.1))
  | .inl (.label x), s => do
    let p ← left (left (L.keyless j s.1)); (fun r => (r.1, some p, r.2)) <$> L.draw p x s.2
  | .inr _, s => pure (false, s)
/-- **The assumption on the mode:** tell generation `j` from an ideal one. -/
def fresh (E : Env ((G ⊕ X) ⊕ Z) (Hashes R X U V)) (j : ℕ) (D : Prober _ (Hashes R X U V) X Y Key Pub Prop) : ℝ :=
  E.Pr (Prod.fst <$> D.serve (realGen L j) none) - E.Pr (Prod.fst <$> D.serve (idealGen L j) (none, []))

/-! ## The reductions, for any statements on two keys -/
variable {rel : S → Key × Key → Prop} (T : Tester S (Key × Key) P V)
/-- With `keep`, the directory stores its proofs, and a statement that comes again gets the stored one. -/
def stored (keep : Bool) (F : Front R X U Y Key Pub V P S N α) : Front R X U Y Key Pub V P S N α :=
  if keep then Prod.fst <$> F.serve (fun
    | .prove s j j' late, l => (l.find? fun y => y.1 = s).elim
        ((fun π => (π, (s, π) :: l)) <$> call (Back.prove s j j' late)) fun y => pure (y.2, l)
    | c, l => (·, l) <$> call c) ([] : List (S × Option P)) else F
/-- The witness of a statement that has exactly one. -/
def only (rel : S → Key × Key → Prop) (s : S) : Option (Key × Key) := if h : ∃! w, rel s w then some h.choose else none
/-- The real back, which asks for its proofs. -/
def askBack : (c : Back ((G ⊕ X) ⊕ Z) X S N) → (Fin N → Option (Key × Pub)) →
    Asker (Pubs R X U) V S Unit P (c.Reply (Hashes R X U V) Y Key Pub P × (Fin N → Option (Key × Pub)))
  | .pass (.inl c), s => (·, s) <$> call (Ask.other c)
  | .pass (.inr z), s => (·, s) <$> call (Ask.hash z)
  | .pub j _, s => (fun k => (k.2, Function.update s j (some k))) <$> (L.key j (s j)).via fun g => call (Ask.other (Sum.inl g))
  | .label j _ x, s => do
      let k ← (L.key j (s j)).via fun g => call (Ask.other (Sum.inl g)); let u : U ← call (Ask.other (Sum.inr x))
      pure (L.label k.1 k.2 u, s)
  | .key j, s => pure ((s j).map (·.1), s)
  | .prove σ .., s => (·, s) <$> call (Ask.prove σ ())
/-- The front with the list of the statements that it has proved. -/
def noting (F : Front R X U Y Key Pub V P S N α) : Front R X U Y Key Pub V P S N (α × List S) := F.serve (fun
  | .prove s j j' late, l => (·, s :: l) <$> call (Back.prove s j j' late)
  | c, l => (·, l) <$> call c) []
/-- Against hiding. The verdict counts if no public key in a statement has two keys. -/
def asker (pubs : S → List Pub) (F : Front R X U Y Key Pub V P S N Prop) : Asker (Pubs R X U) V S Unit P Prop :=
  (fun r => r.1.1 ∧ ∀ p ∈ r.1.2.flatMap pubs, ¬ Double L.opens p) <$> (noting F).serve (askBack L) fun _ => none
/-- Against binding: the real game, which prints the public keys in its statements. -/
def namer (Γ : System rel V P K) (pubs : S → List Pub) (keep : Bool) (F : Front R X U Y Key Pub V P S N α) :
    World (Pubs R X U) V (List Pub) := (·.2.flatMap pubs) <$> L.real Γ (stored keep (noting F))
section
variable (two : Bool) (t : ℕ)
/-- Is `k` the key of generation `j`? An ideal generation has none. -/
def isKey (s : Held X Y Key Pub N) (j : Fin N) (k : Key) : Prober _ (Hashes R X U V) X Y Key Pub Bool :=
  match s.keys j with
  | some k₀ => pure (k₀.1 = k)
  | none => if s.fakes j = none ∧ j = t then call (Sum.inr k) else pure false
/-- The back of the distinguisher. It simulates every proof, and notes the generations of its keys, the oldest note first. -/
def back : (c : Back ((G ⊕ X) ⊕ Z) X S N) → Held X Y Key Pub N × T.σ × List (S × Fin N × Fin N) →
    Prober _ (Hashes R X U V) X Y Key Pub
      (c.Reply (Hashes R X U V) Y Key Pub P × Held X Y Key Pub N × T.σ × List (S × Fin N × Fin N))
  | .pass (.inl c), s => (·, s) <$> call (Sum.inl (Tell.pass (Sum.inl c)))
  | .pass (.inr z), s => do
      let right ← ((T.guess s.2.1 z).bind fun x => (s.2.2.find? (·.1 = x.1)).map (x.2, ·.2)).elim (pure false) fun x =>
        if x.2.1 = x.2.2 then (x.1.1 = x.1.2 && ·) <$> isKey t s.1 x.2.1 x.1.1
        else do pure ((← isKey t s.1 x.2.1 x.1.1) && (← isKey t s.1 x.2.2 x.1.2))
      (·, s) <$> (T.answer s.2.1 right z).via fun z => call (Sum.inl (Tell.pass (Sum.inr z)))
  | .pub j late, (s, u) => match source two t j late with
    | .real => (fun k => (k.2, { s with keys := Function.update s.keys j (some k) }, u)) <$>
        (L.key j (s.keys j)).via fun g => call (Sum.inl (Tell.pass (Sum.inl (Sum.inl g))))
    | .ideal => (fun p => (p, { s with fakes := Function.update s.fakes j (some p) }, u)) <$>
        (L.keyless j (s.fakes j)).via fun g => call (Sum.inl (Tell.pass (Sum.inl (Sum.inl g))))
    | .oracle => (·, s, u) <$> call (Sum.inl Tell.pub)
  | .label j late x, (s, u) => match source two t j late with
    | .real => do
      let k ← (L.key j (s.keys j)).via fun g => call (Sum.inl (Tell.pass (Sum.inl (Sum.inl g))))
      let a : U ← call (Sum.inl (Tell.pass (Sum.inl (Sum.inr x)))); pure (L.label k.1 k.2 a, s, u)
    | .ideal => do
      let p ← (L.keyless j (s.fakes j)).via fun g => call (Sum.inl (Tell.pass (Sum.inl (Sum.inl g))))
      (fun r => (r.1, { s with tables := Function.update s.tables j r.2 }, u)) <$> L.draw p x (s.tables j)
    | .oracle => (·, s, u) <$> call (Sum.inl (Tell.label x))
  | .key j, s => pure (if two ∧ j = t then none else (s.1.keys j).map (·.1), s)
  | .prove σ j j' _, s => (fun r => (r.1, s.1, r.2, s.2.2 ++ [(σ, j, j')])) <$>
      (T.simulate σ s.2.1).via fun z => call (Sum.inl (Tell.pass (Sum.inr z)))
/-- The distinguisher for generation `t`, in the first or second round of steps. It runs the attacker once. -/
def teller (F : Front R X U Y Key Pub V P S N α) : Prober _ (Hashes R X U V) X Y Key Pub α :=
  Prod.fst <$> F.serve (back L T two t) (⟨fun _ => none, fun _ => none, fun _ => [], []⟩, T.start, [])
end

/-- **Theorem 2.** With `N` generations the advantage is at most two gaps of hiding, two chances that an honest public key has a
second key, and 4N advantages against one generation. No count is needed, so the bound holds for the shadows of quantum attackers. -/
def QPrivacy : Prop := ∀ (G X U Y Key Pub Z P K : Type) (R : G → Type) (V : Z → Type) (N : ℕ) [NeZero N]
    (L : Labelling R U Y Key Pub) (Γ : System L.rel V P K) (T : Tester _ (Key × Key) P V) (keep : Bool)
    (cut : List (Y × Y) → List (List (Y × Y))) (E : Env G R) (νX : X → PMF U) (E₀ : Env Z V) (A : Attacker R X U Y Key Pub V P N),
  let W := world E νX E₀
  let F b := stored keep (run cut b A)
  (∀ l, ∀ s ∈ cut l, s ⊆ l) →
  |W.Pr (L.real Γ (Prod.fst <$> F false)) - W.Pr (L.real Γ (Prod.fst <$> F true))| ≤
    ∑ b, (max (gap Γ T W (only L.rel) (kept keep (asker L Says.pubs (Prod.fst <$> run cut b A))))
        (gap Γ T W (only L.rel) (kept keep (asker L Says.pubs ((¬ ·.1) <$> run cut b A)))) + doubles L.opens W (namer L Γ Says.pubs keep (run cut b A))) +
    ∑ b, ∑ two, ∑ t : Fin N, |fresh L W t (teller L T two t ((fun r => r.1 ∧ (two → r.2 = some t)) <$> F b))|
end Vrf.Transparency.Post
