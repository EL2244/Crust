import Vrf.Transparency.Statement.Histories
import Vrf.Transparency.Statement.AllIdeal
/-! # Privacy of the anchored directory: the game of Theorem 4

All hashes at whose values a secret key is used are random oracles. The digest is any fixed function. The attacker picks the
commitments to values itself and gets each entry as it is made, so it sees more than an auditor does. -/
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Alternating
variable {X Key S F Sh C Sd Z P K α : Type} [Field F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}

/-- What a generation's key is applied to: a name, the first point of a label, or a mask of a rotation. -/
inductive Arg (X S F Sd : Type) | name (x : X) | entry (p : Pk S F) (y : F) | mask (s : Sd) (i : ℕ)
/-- The other oracles: those of key generation, the four further points of a label, and the challenge of a rotation. -/
abbrev Ora (S F C P : Type) := ((Bool × S) ⊕ (Bool × S) × F) ⊕ (Pk S F × F) ⊕ Closing S F C (Option P × Option P)
abbrev Ora.Ans (S F C P Sd : Type) [Field F] : Ora S F C P → Type :=
  Two (KeyHash S F) (Two (fun _ => Fin 4 → F) fun _ => (Fin 4 → F) × Sd)
/-- The even form in every generation. A name's hash goes through `αu + β`, and the other hashes are used as they are. -/
def labelling [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] (E : Key → Equiv.Perm F) :
    Labelling (Ora.Ans S F C P Sd) (F ⊕ F) F Key (Pub S F) where
  keygen _ := left ((Alternating.labelling E).keygen 0)
  opens p k := E k p.h = p.c
  label k p := fun | .inl u => E k (p.α * u + p.β) | .inr h => E k h
  fits _ p := p.odd = false
  honest _ _ _ _ _ := ⟨rfl, rfl⟩
  fake _ := left ((Alternating.labelling E).fake 0)
  next _ _ := unif F
abbrev All (X S F C P Sd : Type) (Z : Type) := (Ora S F C P ⊕ Arg X S F Sd) ⊕ Z
abbrev All.Ans (X S F C P Sd : Type) [Field F] (V : Z → Type) : All X S F C P Sd Z → Type :=
  Hashes (Ora.Ans S F C P Sd) (Arg X S F Sd) (F ⊕ F) V
/-- All oracles are random. -/
def world [Fintype F] [Fintype Sd] [Nonempty Sd] (ν : (z : Z) → PMF (V z)) : Env _ (All.Ans X S F C P Sd V) :=
  Transparency.world (.random fun | .inl c => keyLaw c | .inr (.inl _) => unif _ | .inr (.inr _) => unif _)
    (fun | .name _ => (unif F).map .inl | _ => (unif F).map .inr) ν

/-! ## The server -/
/-- The attacker's calls. `put` registers or updates the name `x₀` or `x₁`, as the bit says. `audit` asks for the anchor check
of the anchors at any labels. -/
inductive Call (H X F C : Type) (N : ℕ)
  | pass (c : H) | put (new : Bool) (x₀ x₁ : X) (com : C) (epoch : ℕ) | audit (ys : List F) | lookup (x : X)
  | rotate (epoch : ℕ) | steal (j : Fin N)
/-- What auditors get at a rotation: the new key, the anchors with their closing labels, both proofs of knowledge, the
shares, and the proofs of the carry check and of the anchor check. -/
abbrev Turn (S F Sh C P : Type) [Field F] :=
  Pub S F × List (F × Entry F C × F) × (Option P × Option P) × List Sh × List (Option P)
abbrev Call.Reply {H : Type} (A : H → Type) (Key S F Sh C P : Type) [Field F] : Call H X F C N → Type
  | .pass c => A c | .put .. => Option (F × Entry F C) | .audit _ => Option (Pub S F × Option P)
  | .lookup _ => Option (Answer Key S F C × Option P) | .rotate _ => Option (Turn S F Sh C P) | .steal _ => Option Key
/-- The server's calls: those to the back, and the sealing of an entry at the label `y`, which gives its key, its five points
and the four values under its key. -/
abbrev Mid (X S F Sh C P Sd Z : Type) [Field F] (N : ℕ) :=
  Transparency.Back (All X S F C P Sd Z) (Arg X S F Sd) (Says S F Sh) N ⊕ (Fin N × Bool × Bool × Pk S F × F)
abbrev Mid.Ans (X Key S F Sh C P Sd : Type) [Field F] (V : Z → Type) (N : ℕ) : Mid X S F Sh C P Sd Z N → Type :=
  Two (Transparency.Back.Reply (All.Ans X S F C P Sd V) F Key (Pub S F) P) fun _ => Key × (Fin 5 → F) × (Fin 4 → F)
abbrev Server (X Key S F Sh C P Sd : Type) [Field F] (V : Z → Type) (N : ℕ) := Prog _ (Mid.Ans X Key S F Sh C P Sd V N)
/-- An entry with its points and the links that it gives and takes. -/
structure Item (F C : Type) where
  (y : F) (entry : Entry F C) (h : Fin 5 → F) (gives takes : Link F)
/-- A name: its anchor's label and `d`, this generation's entries, the older records, all records, and the link that its last
entry gives. -/
structure Slot (X Key S F C : Type) where
  (x : X) (y d : F) (chain : List (Opening Key C)) (past all : List (Pk S F × F × F × Opening Key C)) (last : Link F)
/-- `names b` are the names registered under the bit `b`. The server stops for good if two entries would share a label. -/
structure Desk (X Key S F C : Type) [Field F] (N : ℕ) where
  (gen : Fin N) (pub : Pub S F) (items : List (Item F C)) (slots : List (Slot X Key S F C)) (names : Bool → List X) (dead : Bool)
def pk (p : Pub S F) : Pk S F := ⟨p.odd, p.seed, p.c⟩
section Server
variable (c : Cipher Key F Sh) (dig : Placed S F C → F) (le : F → F → Bool)
  (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
  (first : ℕ) (hidden : X → Prop) (b : Bool)
def back' (q : Transparency.Back (All X S F C P Sd Z) (Arg X S F Sd) (Says S F Sh) N) :
    Server X Key S F Sh C P Sd V N (q.Reply (All.Ans X S F C P Sd V) F Key (Pub S F) P) := call (Sum.inl q)
def hashOf (a : Arg X S F Sd) : Server X Key S F Sh C P Sd V N F :=
  (fun u : F ⊕ F => u.elim id id) <$> back' (.pass (Sum.inl (Sum.inr a)))
/-- A new entry of the name `x` at the label `y`, which takes the link `z`. -/
def place (j : Fin N) (p : Pub S F) (x : X) (y : F) (z : Link F) (kind : Kind) (com : C) (epoch : ℕ) :
    Server X Key S F Sh C P Sd V N (Item F C × Opening Key C) := do
  let r : Key × (Fin 5 → F) × (Fin 4 → F) ← call (Sum.inr (j, decide (first ≤ j), decide (hidden x), pk p, y))
  let e : Entry F C := ⟨r.2.2 0, z.2.1 + r.2.2 1, z.2.2 + r.2.2 2, kind, com, epoch⟩
  pure (⟨y, e, r.2.1, (r.2.2 3, z.2.1, if kind = .carried then z.2.2 else dig (pk p, y, e)), z⟩, ⟨r.1, kind, com, epoch⟩)
def Item.anchorRow (a : Item F C) : AnchorRow F := ⟨a.y, a.entry.t, a.entry.c, a.h 0, a.h 1, a.h 2⟩
/-- The row of the item at place `a.2` in the cycle of `n` masks, each with its hash and its value. -/
def carryRow (p : Pub S F) (γ : Fin 4 → F) {n : ℕ} (m : Fin n → F × F) (old : Bool) (a : Item F C × ℕ) : CarryRow F Sh :=
  let at' (i : ℕ) := if h : i < n then m ⟨i, h⟩ else 0
  let takes := !old || a.1.entry.kind = .update
  ⟨if old then a.1.y else a.1.takes.1, a.1.entry.t, a.1.entry.c, a.1.entry.e, dig (pk p, a.1.y, a.1.entry), a.1.h,
    (at' a.2).1, (at' ((a.2 + 1) % n)).1,
    (if old then c.G γ a.1.gives else 0) + (if takes then c.G γ a.1.takes else 0) +
      c.short ((at' a.2).2 + (at' ((a.2 + 1) % n)).2), old, takes, a.1.entry.kind ≠ .carried⟩
/-- The end of a rotation into generation `j` with the key `p`, once the new anchors `r` are placed. `π₀` shows
knowledge of the old key. -/
def carry (π₀ : Option P) (t : Desk X Key S F C N) (j : Fin N) (p : Pub S F) (r : List (Slot X Key S F C × Item F C × Opening Key C)) :
    Server X Key S F Sh C P Sd V N (Option (Turn S F Sh C P) × Desk X Key S F C N) := do
  let late := decide (first ≤ j)
  let old := t.items.mergeSort fun a a' => le a.y a'.y
  let new := (r.map (·.2.1)).mergeSort fun a a' => le a.y a'.y
  let known := (π₀, ← back' (.prove (.direct p []) j j late))
  let anchors := new.map fun a => (a.y, a.entry, a.takes.1)
  let γ : (Fin 4 → F) × Sd ← back' (.pass (Sum.inl (Sum.inl (Sum.inr (Sum.inr
    (pk t.pub, pk p, old.map fun a => (a.y, a.entry), anchors, known))))))
  let m ← each (old.length + new.length) fun i => do
    let a ← hashOf (.mask γ.2 i); let z : F ← back' (.label j late (.mask γ.2 i)); pure (a, z)
  let rows := old.zipIdx.map (carryRow c dig t.pub γ.1 m true)
  let rows' := (new.zipIdx old.length).map (carryRow c dig p γ.1 m false)
  let π₁ ← (cut rows).mapM fun l => back' (.prove (.carry t.pub p γ.1 l) t.gen j late)
  let π₂ ← (cut rows').mapM fun l => back' (.prove (.carry p p γ.1 l) j j late)
  let π₃ ← (cutA (new.map (·.anchorRow))).mapM fun l => back' (.prove (.anchors p l) j j late)
  pure (some (p, anchors, known, (rows ++ rows').map (·.share), π₁ ++ π₂ ++ π₃), { t with
    gen := j, pub := p, items := new
    slots := r.map fun s => ⟨s.1.x, s.2.1.y, s.1.last.2.2, [s.2.2], s.1.all, s.1.all, s.2.1.gives⟩ })
/-- The server with the bit `b`. Names may differ only if both are hidden, from generation `first` on, and the request is
valid under both bits. `le` orders labels, and `cutA` and `cut` cut rows into shards. Every refusal is `none`. -/
def server [Inhabited C] : (q : Call (All X S F C P Sd Z) X F C N) → Desk X Key S F C N →
    Server X Key S F Sh C P Sd V N (q.Reply (All.Ans X S F C P Sd V) Key S F Sh C P × Desk X Key S F C N)
  | .pass q, t => (·, t) <$> back' (.pass q)
  | .put new x₀ x₁ com epoch, t =>
    if t.dead ∨ ¬ (x₀ = x₁ ∨ first ≤ t.gen ∧ hidden x₀ ∧ hidden x₁) ∨ (x₀ ∈ t.names false ↔ new) ∨ (x₁ ∈ t.names true ↔ new)
    then pure (none, t) else
    let x := if b then x₁ else x₀
    match t.slots.find? (·.x = x) with
    | none => do
      let u ← hashOf (.name x); let y : F ← back' (.label t.gen (first ≤ t.gen) (.name x))
      if y ∈ t.items.map (·.y) then pure (none, { t with dead := true }) else
      let r ← place dig first hidden t.gen t.pub x y (y, u, 0) .registered com epoch
      pure (some (y, r.1.entry), { t with
        items := t.items ++ [r.1], names := fun b => (if b then x₁ else x₀) :: t.names b
        slots := t.slots ++ [⟨x, y, 0, [r.2], [], [(pk t.pub, y, 0, r.2)], r.1.gives⟩] })
    | some s => if s.last.1 ∈ t.items.map (·.y) then pure (none, { t with dead := true }) else do
      let r ← place dig first hidden t.gen t.pub x s.last.1 s.last .update com epoch
      pure (some (s.last.1, r.1.entry), { t with
        items := t.items ++ [r.1]
        slots := t.slots.map fun s' => if s'.x = x then { s with
          chain := s.chain ++ [r.2], all := (pk t.pub, s.last.1, s.last.2.2, r.2) :: s.all, last := r.1.gives } else s' })
  | .audit ys, t => if t.dead then pure (none, t) else (fun π => (some (t.pub, π), t)) <$>
      back' (.prove (.anchors t.pub ((ys.filterMap fun y => t.items.find? fun a => a.y = y ∧ a.entry.kind ≠ .update).map (·.anchorRow)))
        t.gen t.gen (first ≤ t.gen))
  | .lookup x, t => if t.dead ∨ first ≤ t.gen ∧ hidden x then pure (none, t) else do
      let u ← hashOf (.name x); let y : F ← back' (.label t.gen (first ≤ t.gen) (.name x))
      let π ← back' (.prove (.direct t.pub [(u, y)]) t.gen t.gen (first ≤ t.gen))
      pure (some ((t.slots.find? (·.x = x)).elim (.absent y) fun s => .present s.y s.d s.chain s.past, π), t)
  | .rotate epoch, t => if h : ¬ t.dead ∧ t.gen.val + 1 < N then do
      let j : Fin N := ⟨_, h.2⟩
      let late := decide (first ≤ j)
      let π₀ ← back' (.prove (.direct t.pub []) t.gen t.gen (first ≤ t.gen))
      let p : Pub S F ← back' (.pub j late)
      let ys : List F ← t.slots.mapM fun s => back' (.label j late (.name s.x))
      let closed : List F := t.slots.map (·.last.1)
      if ¬ ys.Nodup ∨ ¬ closed.Nodup ∨ ∃ y ∈ closed, y ∈ t.items.map (·.y) then pure (none, { t with dead := true }) else
      let r ← (t.slots.zip ys).mapM fun s => (s.1, ·) <$> place dig first hidden j p s.1.x s.2 s.1.last .carried default epoch
      carry c dig le cutA cut first π₀ t j p r
      else pure (none, t)
  | .steal j, t => if j ≤ t.gen ∧ j.val < first then (·, t) <$> back' (.key j) else pure (none, t)
abbrev Attacker (X Key S F Sh C P Sd : Type) [Field F] (V : Z → Type) (N : ℕ) :=
  Prog (Call (All X S F C P Sd Z) X F C N) (Call.Reply (All.Ans X S F C P Sd V) Key S F Sh C P) Prop
def run [Inhabited C] [NeZero N] (A : Attacker X Key S F Sh C P Sd V N) : Server X Key S F Sh C P Sd V N Prop := do
  let p : Pub S F ← back' (.pub 0 (first ≤ 0))
  Prod.fst <$> A.serve (server c dig le cutA cut first hidden b) ⟨0, p, [], [], fun _ => [], false⟩
end Server

/-! ## Sealing -/
abbrev Below (X Key S F Sh C P Sd : Type) [Field F] (V : Z → Type) (N : ℕ) :=
  Prog (Transparency.Back (All X S F C P Sd Z) (Arg X S F Sd) (Says S F Sh) N) (Transparency.Back.Reply (All.Ans X S F C P Sd V) F Key (Pub S F) P)
variable (c : Cipher Key F Sh)
def firstPoint (p : Pk S F) (y : F) : Below X Key S F Sh C P Sd V N F :=
  (fun u : F ⊕ F => u.elim id id) <$> call (Transparency.Back.pass (Sum.inl (Sum.inr (Arg.entry p y))))
/-- The real sealing, at the further points `h`. -/
def sealAt (j : Fin N) (late : Bool) (p : Pk S F) (y : F) (h : Fin 4 → F) :
    Below X Key S F Sh C P Sd V N (Key × (Fin 5 → F) × (Fin 4 → F)) := do
  let h₀ ← firstPoint p y; let z : F ← call (Transparency.Back.label j late (Arg.entry p y))
  pure (c.cut z, Fin.cons h₀ h, fun i => c.E (c.cut z) (h i))
def points (p : Pk S F) (y : F) : Below X Key S F Sh C P Sd V N (Fin 4 → F) :=
  call (Transparency.Back.pass (Sum.inl (Sum.inl (Sum.inr (Sum.inl (p, y))))))
def sealed (T : Server X Key S F Sh C P Sd V N α) : Below X Key S F Sh C P Sd V N α := T.via fun
  | .inl q => call q
  | .inr (j, late, _, p, y) => do sealAt c j late p y (← points p y)
/-- The step for the hidden entry number `i`, with four pairs `w`. Only entries whose points nobody has asked for are counted.
Earlier ones get random values. This one gets the pairs, and its points are set for all later calls. The state holds the count,
the places whose points were asked for, and the place of the pairs. -/
def planted [Fintype F] (i : ℕ) (w : Fin 4 → F × F) (T : Server X Key S F Sh C P Sd V N α) : Below X Key S F Sh C P Sd V N α :=
  let pts (s : Option (Pk S F × F)) (p : Pk S F) (y : F) : Below X Key S F Sh C P Sd V N (Fin 4 → F) :=
    if s = some (p, y) then pure fun k => (w k).1 else points p y
  Prod.fst <$> T.serve (fun
    | .inl (.pass (.inl (.inl (.inr (.inl z))))), s => (·, s.1, z :: s.2.1, s.2.2) <$> pts s.2.2 z.1 z.2
    | .inl q, s => (·, s) <$> call q
    | .inr (j, late, hid, p, y), s =>
      let new := late ∧ hid ∧ (p, y) ∉ s.2.1
      (·, if new then s.1 + 1 else s.1, (p, y) :: s.2.1, if new ∧ s.1 = i then some (p, y) else s.2.2) <$>
      if new ∧ s.1 < i then do
        let h ← points p y; let h₀ ← firstPoint p y; let v ← sample (unif (Fin 4 → F))
        pure (c.cut 0, Fin.cons h₀ h, v)
      else if new ∧ s.1 = i then (fun h₀ => (c.cut 0, Fin.cons h₀ fun k => (w k).1, fun k => (w k).2)) <$> firstPoint p y
      else do sealAt c j late p y (← pts s.2.2 p y)) ((0 : ℕ), ([] : List (Pk S F × F)), none)

/-! ## The claim -/
/-- The public keys that a statement names. -/
def Says.pubs : Says S F Sh → List (Pub S F) | .direct p _ | .anchors p _ => [p] | .carry p p' .. => [p, p']
variable [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] (Γ : System (c.rel (S := S)) V P K)
/-- The weak-PRF distinguisher for the hidden entry number `i`. It takes four pairs, and runs the server once with all late
generations ideal. -/
def sealer (i : ℕ) (T : Server X Key S F Sh C P Sd V N Prop) :
    Prog (All X S F C P Sd Z ⊕ Unit) (Two (All.Ans X S F C P Sd V) fun _ => F × F) Prop := do
  let w ← each 4 fun _ => call (Sum.inr ())
  left ((labelling c.E).allIdeal Γ (planted c i w T))
/-- The attacker makes at most `a` registrations and updates, and at most `q'` queries to the points of labels. -/
def Attacker.Fits (A : Attacker X Key S F Sh C P Sd V N) (a q' : ℕ) : Prop :=
  Law.Calls (· matches .put ..) A a ∧ Law.Calls (· matches .pass (.inl (.inl (.inr (.inl _))))) A q'
/-- **Theorem 4** for any proof system with fresh coins that hides up to a guess holding both keys. With `N` generations and
`m` entries of hidden names from generation `first` on, the advantage is at most two errors of hiding, 2N stray keys, 4N
advantages against one generation, 2m against the weak PRF, and the chance that the points of a new hidden label were asked
for before. -/
def Theorem4 : Prop := ∀ (X Key S F Sh C Sd Z P K : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Key] [Nonempty Key]
    [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] (V : Z → Type) (N : ℕ) [NeZero N] (c : Cipher Key F Sh)
    (Γ : System (c.rel (S := S)) V P K) (read : K → Key × Key) (dig : Placed S F C → F) (le : F → F → Bool)
    (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
    (first : ℕ) (hidden : X → Prop) (ν : (z : Z) → PMF (V z)) (εzk : ℕ → ℕ → ℝ) (g np nv ns q n m a q' : ℕ)
    (A : Attacker X Key S F Sh C P Sd V N),
  let T b := run c dig le cutA cut first hidden b A
  Setting F Sh → (unif F).map c.cut = unif Key →
  ¬ Γ.once → Γ.Lawful g np nv ns → Γ.Hides ν εzk → (∀ w, read (Γ.secret w) = w) →
  (∀ l, ∀ s ∈ cutA l, s ⊆ l) → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ b, Front.Fits (sealed c (T b)) q n) →
  (∀ b, Law.Calls (· matches .inr (_, true, true, _)) (T b) m) → A.Fits a q' →
  |(world ν).Pr ((labelling c.E).real Γ (sealed c (T false))) - (world ν).Pr ((labelling c.E).real Γ (sealed c (T true)))| ≤
    2 * εzk (q + n * max np ns) n + 2 * N * (Fintype.card Key / Fintype.card F) +
    ∑ b, ∑ test, ∑ t : Fin N,
      |(labelling c.E).fresh (world ν) t ((labelling c.E).teller Γ read Says.pubs false test t (sealed c (T b)))| +
    ∑ b, ∑ i ∈ Finset.range m, |weakPrf (world ν) (fun k => c.E k) (sealer c Γ i (T b))| +
    2 * (a * N) * (q' + a * N) / Fintype.card F
end Vrf.Transparency.Anchored
