import Vrf.Ring.Quantum.Statement.Games
/-! # Theorem 1, parts 3 and 4, against quantum queries

The games are the shared ones, with `U` honest members. Three reductions play the members: to zero knowledge with tests, to the weak
PRF game with tests, and to simulation soundness. Nothing is extracted. Once values and public keys are uniform strings, a new
statement on an honest key or value has no witness. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom
open Quantum (Tabled)
namespace Scheme
variable {W : Ideal.World} {K X M V Y α Q : Type} {R : Q → Type} {S : Scheme W K X M V} {U : ℕ}

/-! ## Playing the members -/
/-- What a reduction plays the members from: the oracles, the values at the word "key" and at inputs, and proofs. -/
structure Back (S : Scheme W K X M V) (U : ℕ) (Y : Type) {Q : Type} (R : Q → Type) where
  (σ : Type) (start : Prog Q R σ)
  oracle : σ → (c : (W.Z ⊕ S.Z) ⊕ X × V) → Prog Q R (S.Hashes Y c)
  value : σ → Fin U × Option X → Prog Q R V
  prove : Fin U → S.St → S.T.Path → σ → Prog Q R (Option S.Pf × σ)
def Back.pub (B : S.Back U Y R) (u : B.σ) (c : Calc W α) : Prog Q R α := c.prog.via fun z => B.oracle u (.inl (.inl z))
variable (L : S.Listed) (T : S.Told) [Fintype K] [Nonempty K]
abbrev Listed.Call' (Y : Type) (U : ℕ) := ((W.Z ⊕ S.Z) ⊕ X × V) ⊕ ((L.vrf Y).system U false).Ask
abbrev Listed.Reply : L.Call' Y U → Type := Two (S.Hashes Y) ((L.vrf Y).system U false).Reply
abbrev Listed.Player (Y : Type) (U : ℕ) (α : Type) := ((L.vrf Y).system U false).Player α
/-- The members' code of `Listed.vrf`, on these parts. -/
def Listed.members (B : S.Back U Y R) : (c : L.Call' Y U) → (Fin U → V) × B.σ → Prog Q R (L.Reply c × (Fin U → V) × B.σ)
  | .inl c, s => (·, s) <$> B.oracle s.2 c
  | .inr (.output e), s => do let v ← B.value s.2 (e.1, some e.2); (fun y : Y => (some y, s)) <$> B.oracle s.2 (.inr (e.2, v))
  | .inr (.act (.prove i l x m _)), s => if s.1 i ∈ l then (L.ring l).elim (pure (some (some none, ()), s)) fun g => do
      let root ← B.pub s.2 (S.T.root g); let p ← B.pub s.2 (L.path l (s.1 i)); let v ← B.value s.2 (i, some x)
      (fun r => (some (some (r.1.map (v, ·)), ()), s.1, r.2)) <$> B.prove i ⟨root, x, m, v⟩ p s.2
    else pure (none, s)
  | .inr (.act (.corrupt _)), s => pure (none, s)
  | .inr (.peek p), _ => p.elim
def Listed.plays (B : S.Back U Y R) (A : L.Player Y U α) : Prog Q R α := do
  let u ← B.start; let pk ← each U fun i => B.value u (i, none)
  Prod.fst <$> (A pk).serve (L.members B) (pk, u)

/-- The outer hash as a side world. -/
abbrev Outs (X V Y : Type) : X × V → Type := fun _ => Y
/-- The oracles, for an attacker that asks for proofs. -/
def wanted {I : Type} : (c : (W.Z ⊕ S.Z) ⊕ X × V) → S.Wants (Outs X V Y) I (S.Hashes Y c)
  | .inl (.inl z) => call (R := Nizk.Ask.Reply (Two W.R (Outs X V Y)) S.RZ S.Pf) (.other (.inl z))
  | .inl (.inr z) => call (R := Nizk.Ask.Reply (Two W.R (Outs X V Y)) S.RZ S.Pf) (.hash z)
  | .inr a => call (R := Nizk.Ask.Reply (Two W.R (Outs X V Y)) S.RZ S.Pf) (.other (.inr a))
/-- **The asker** draws the keys, and hands in each statement with its witness. -/
def asking (S : Scheme W K X M V) (U : ℕ) (Y : Type) :
    S.Back U Y (Nizk.Ask.Reply (G := W.Z ⊕ X × V) (S := S.St) (W := S.Wit) (Two W.R (Outs X V Y)) S.RZ S.Pf) where
  σ := Fin U → K
  start := sample (unif _)
  oracle _ := wanted
  value k e := (S.F (k e.1) e.2).prog.via fun z => wanted (Y := Y) (.inl (.inl z))
  prove i s p k := do
    let w ← (S.wit s (k i) p).prog.via fun z => wanted (Y := Y) (.inl (.inl z))
    (·, k) <$> call (R := Nizk.Ask.Reply (Two W.R (Outs X V Y)) S.RZ S.Pf) (.prove s w)
def Listed.asker (A : L.Player Y U Prop) : S.Wants (Outs X V Y) S.Wit Prop := L.plays (S.asking U Y) A

/-- The teller's side world: the proof system's oracles and the outer hash. -/
abbrev Sides (S : Scheme W K X M V) (Y : Type) : S.Z ⊕ X × V → Type := Two S.RZ (Outs X V Y)
abbrev Tells (S : Scheme W K X M V) (U : ℕ) (Y : Type) := Two (Two W.R (S.Sides Y)) (Tell U K (Option X) V)
def world (p : Prog W.Z W.R α) : Prog _ (S.Tells U Y) α := p.via fun z => call (R := S.Tells U Y) (.inl (.inl z))
def hashing (z : S.Z) : Prog _ (S.Tells U Y) (S.RZ z) := call (R := S.Tells U Y) (.inl (.inr (.inl z)))
/-- The test (n, g) goes to the member who made the proof number n, with the key of g. A pass gives the witness. -/
def tested (l : List (Fin U × S.St × S.T.Path)) (t : ℕ × S.G) : Prog _ (S.Tells U Y) (Option S.Wit) :=
  l[t.1]?.elim (pure none) fun e => do
    let ok : Bool ← call (R := S.Tells U Y) (.inr (.inr (e.1, S.keyOf t.2)))
    if ok then (fun w => (some w).filter fun w => decide (S.Γ.secret w = t.2)) <$> world (S.wit e.2.1 (S.keyOf t.2) e.2.2).prog
    else pure none
/-- **The teller** asks for the values, simulates the proofs, and lists who proved what. -/
def Told.telling (U : ℕ) (Y : Type) : S.Back U Y (S.Tells U Y) where
  σ := T.τ × List (Fin U × S.St × S.T.Path)
  start := pure (T.start, [])
  oracle u
    | .inl (.inl z) => world (call z)
    | .inl (.inr z) => (T.query u.1 z).via fun | .inl z => hashing z | .inr t => tested u.2 t
    | .inr a => call (R := S.Tells U Y) (.inl (.inr (.inr a)))
  value _ e := call (R := S.Tells U Y) (.inr (.inl e))
  prove i s p u := do
    let c ← world (S.inst s).prog
    (fun r => (r.1, r.2, u.2 ++ [(i, s, p)])) <$> (T.simulate (s, c) u.1).via hashing
def Listed.teller (A : L.Player Y U Prop) : Teller W (S.Sides Y) U K (Option X) V Prop := L.plays (T.telling U Y) A

section
variable [Fintype X] [Fintype V] [Nonempty V]
/-- **The liar** draws all public keys and values, asks for simulated proofs, and hands in the claim. An empty claim becomes `d`. -/
def lying (S : Scheme W K X M V) (U : ℕ) (Y : Type) :
    S.Back U Y (Nizk.Ask.Reply (G := W.Z ⊕ X × V) (S := S.St) (W := Unit) (Two W.R (Outs X V Y)) S.RZ S.Pf) where
  σ := Fin U × Option X → V
  start := sample (unif _)
  oracle _ := wanted
  value f e := pure (f e)
  prove _ s _ f := (·, f) <$> call (R := Nizk.Ask.Reply (Two W.R (Outs X V Y)) S.RZ S.Pf) (.prove s ())
def Listed.forger (d : S.St × S.Pf) (claim : α → (L.vrf Y).Claim) (A : L.Player Y U α) : S.Wants (Outs X V Y) Unit (S.St × S.Pf) := do
  (L.sub (claim (← L.plays (S.lying U Y) A))).elim (pure d) fun u =>
    (fun root => (⟨root, u.x, u.m, u.v⟩, u.π)) <$> (S.T.root u.ring).prog.via fun z => wanted (Y := Y) (.inl (.inl z))
end

/-! ## The judge as a player -/
/-- Passes each call on, and keeps the game's log. -/
def Listed.noting : (c : L.Call' Y U) → ((L.vrf Y).system U false).Log → Prog _ (L.Reply (Y := Y) (U := U)) (L.Reply c × ((L.vrf Y).system U false).Log)
  | .inl c, l => (·, l) <$> call (R := L.Reply) (.inl c)
  | .inr (.peek p), _ => p.elim
  | .inr c, l => (fun r => (r, ⟨c, r⟩ :: l)) <$> call (R := L.Reply) (.inr c)
/-- The forger, and then the test of `Core.Ring.forges`, which reads no secret key. -/
def Listed.forging (A : L.Player Y U (L.vrf Y).Claim) : L.Player Y U Prop := fun pk => do
  let r ← (A pk).serve L.noting []
  up ((L.vrf Y).forges (c := false) r.1 (pk, fun _ => Classical.arbitrary K, r.2))
/-- The framer, and then the test of `Core.Ring.frames`, with the member's output by a request. -/
def Listed.framing (A : L.Player Y U (Fin U × X × (L.vrf Y).Claim)) : L.Player Y U Prop := fun pk => do
  let ((i, x, g), l) ← (A pk).serve L.noting []
  let v ← up ((L.vrf Y).check g)
  let y : Option Y ← call (R := L.Reply) (.inr (.output (i, x)))
  pure (v ≠ none ∧ v = y ∧ (.corrupt i, true) ∉ Core.System.acts l ∧
    (x = g.2.1 → ∀ a, (.prove i g.1 g.2.1 g.2.2.1 a, true) ∉ Core.System.acts l))

/-! ## Marks -/
/-- The calls of the proof system's oracles, and these with the calls of public oracles that `o` marks. -/
def onHash {E : Type} : ((W.Z ⊕ S.Z) ⊕ X × V) ⊕ E → Bool | .inl (.inl (.inr _)) => true | _ => false
def onBase {E : Type} (o : W.Z → Bool) : ((W.Z ⊕ S.Z) ⊕ X × V) ⊕ E → Bool | .inl (.inl c) => c.elim o all | _ => false
def Listed.onAct : L.Call' Y U → Bool | .inr (.act _) => true | _ => false
variable [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] (E₀ : Env S.Z S.RZ)
/-- ε_zk + ε_tell, at the asker and the teller. -/
def Listed.hides (A : L.Player Y U Prop) : ℝ :=
  T.gap (outerHash X V Y) E₀ (L.asker A) + tell S.F (Core.beside E₀ (outerHash X V Y)) (L.teller T A)
/-- A root names one list, on all tables. A table of keys is its own root. For a hash tree this fails, and two lists with one root,
of which the attacker names one and a member was asked on the other, are a further term. -/
def Listed.One : Prop := ∀ ω l l' g g', L.ring l = some g → L.ring l' = some g' → (S.T.root g).val ω = (S.T.root g').val ω → l = l'
end Scheme
open Scheme

/-- **Part 3,** with `q` queries in `d` layers and `h` classical ones to `H′`, and `n` requests. The further terms are a query at a value
that was not revealed, two members with one value on an input, and two members with one output. -/
def QBlinds : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (L : S.Listed) (T : S.Told) (E₀ : Env S.Z S.RZ) (U : ℕ), T.Lifts →
  (L.told T Y U).Still (unif Y) 1 ∧ ∀ (A : L.Player Y U Prop) (q d h n : ℕ), Tabled E₀ all →
  (∀ pk, Counted Sum.isLeft onOut 1 q d h (A pk)) → Sends Sum.isLeft A n →
  Core.Ring.Blind.delta (S.upon E₀ Y) (L.told T Y U) (unif Y) A ≤ L.hides T E₀ A
    + √(Core.work q d h * (U / Fintype.card V)) + n * U / Fintype.card V + n * U / Fintype.card Y
/-- **Part 4.** A forgery needs a uniform public key with an opening. A frame needs a collision of `H′`, or a uniform value, among the
n + 1 that are asked for, with an opening or equal to another member's. -/
def QForge : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (L : S.Listed) (T : S.Told) (E₀ : Env S.Z S.RZ) (U : ℕ) (c : S.St × S.Pf),
  T.Lifts → Tabled E₀ all → let P := L.vrf Y; let E := S.upon E₀ Y
  (L.Read → ∀ A, (P.system U false).chance E P.forges A ≤
    L.hides T E₀ (L.forging A) + T.lies (outerHash X V Y) E₀ (L.forger c id A) + U * Fintype.card K / Fintype.card V) ∧
  (L.One → ∀ A (q d h n : ℕ), (∀ pk, Counted Sum.isLeft onOut 1 q d h (A pk)) → Sends Sum.isLeft A n →
    (P.system U false).chance E P.frames A ≤ L.hides T E₀ (L.framing A) + T.lies (outerHash X V Y) E₀ (L.forger c (·.2.2) A)
      + Core.work q d (h + n + 1) ^ 2 / Fintype.card Y + (n + 1) * (Fintype.card K + U) / Fintype.card V)
/-- **The lifts.** Each reduction keeps the attacker's slots and layers. A query of the proof system's oracles costs one such query, or
one test and one witness. Values are asked for classically, one for each key and each request. The judge adds a root, the public data and the verifier's `nv` calls. -/
def HonestLifts : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (L : S.Listed) (T : S.Told) (U : ℕ) (o : W.Z → Bool) (f i w r t nv q d h n : ℕ),
  T.Lifts → S.Plain → S.Costs o f i w r → (∀ l v, (L.path l v).prog.Calls o t) → (∀ s π, Law.Calls all (S.Γ.verify s π) nv) →
  (∀ A : L.Player Y U Prop, (Played Sum.isLeft onHash 1 q d h A → ((∀ pk, Law.Calls L.onAct (A pk) n) → (L.asker A).Fits S q d h n) ∧
      Counted Tell.oracle Tell.test 1 q d h (L.teller T A)) ∧ (Sends Sum.isLeft A n →
      Law.Calls (· matches .inr (.inl (_, some _))) (L.teller T A) n ∧ (Played Sum.isLeft (onBase o) 1 q d h A →
      (L.teller T A).Fits o (w + 1) q d (n * (r + t + i) + (w + 1) * h) (U + n)))) ∧
  (∀ (α : Type) c claim (A : L.Player Y U α), Played Sum.isLeft onHash 1 q d h A → (∀ pk, Law.Calls L.onAct (A pk) n) →
    (L.forger c claim A).Fits S q d h n) ∧
  let Judged {α : Type} (A : L.Player Y U α) (B : L.Player Y U Prop) (m : ℕ) :=
    (Played Sum.isLeft onHash 1 q d h A → Played Sum.isLeft onHash 1 q d (h + nv) B) ∧
    (Played Sum.isLeft (onBase o) 1 q d h A → Played Sum.isLeft (onBase o) 1 q d (h + (r + i + nv)) B) ∧
    (Sends Sum.isLeft A n → Sends Sum.isLeft B (n + m) ∧ ∀ pk, Law.Calls L.onAct (B pk) n)
  (∀ A, Judged A (L.forging A) 0) ∧ ∀ A, Judged A (L.framing A) 1
/-- **Parts 3 and 4 on a proof system with bounds ε and b.** The attacker makes `q` queries in `d` layers and `h` calls to the proof system's
oracles, `q'`, `d'`, `h'` to H′, and `n` requests. What is left is ε_tell. -/
def Scheme.Listed.Honest {W : Ideal.World} {K X M V : Type} [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    {S : Scheme W K X M V} (L : S.Listed) (T : S.Told) (E₀ : Env S.Z S.RZ) (ε b : (q d h n : ℕ) → ℝ) (nv : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (U q d h q' d' h' n : ℕ),
  let P := L.vrf Y; let E := S.upon E₀ Y; let told (A : L.Player Y U Prop) := tell S.F (Core.beside E₀ (outerHash X V Y)) (L.teller T A)
  let Fits {α : Type} (A : L.Player Y U α) := Played Sum.isLeft onHash 1 q d h A ∧ Sends Sum.isLeft A n
  let Outs {α : Type} (A : L.Player Y U α) := ∀ pk, Counted Sum.isLeft onOut 1 q' d' h' (A pk)
  (L.told T Y U).Still (unif Y) 1 ∧
  (∀ A, Fits A → Outs A → Core.Ring.Blind.delta E (L.told T Y U) (unif Y) A ≤ ε q d h n + told A
    + √(Core.work q' d' h' * (U / Fintype.card V)) + n * U / Fintype.card V + n * U / Fintype.card Y) ∧
  (L.Read → ∀ A, Fits A → (P.system U false).chance E P.forges A ≤ ε q d (h + nv) n + told (L.forging A)
    + b q d h n + U * Fintype.card K / Fintype.card V) ∧
  (L.One → ∀ A, Fits A → Outs A → (P.system U false).chance E P.frames A ≤ ε q d (h + nv) n + told (L.framing A)
    + b q d h n + Core.work q' d' (h' + n + 1) ^ 2 / Fintype.card Y + (n + 1) * (Fintype.card K + U) / Fintype.card V)
def HonestBound : Prop := ∀ (W : Ideal.World) (K X M V : Type) [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Nonempty V]
    (S : Scheme W K X M V) (L : S.Listed) (T : S.Told) (E₀ : Env S.Z S.RZ) ε b nv, Nonempty (S.St × S.Pf) → T.Lifts → Tabled E₀ all →
  (∀ s π, Law.Calls all (S.Γ.verify s π) nv) → T.Hides E₀ ε → T.Sound E₀ b → L.Honest T E₀ ε b nv
/-- A budget for more oracles is one for fewer, and the teller's side world holds tables. -/
def HonestMarks : Prop := (∀ (I Q α : Type) (R : Q → Type) (a o m : Q → Bool) j q d h (p : I → Prog Q R α),
  Played a o j q d h p → (∀ x, m x → o x) → Played a m j q d h p) ∧
  ∀ (Z X V Y : Type) (R : Z → Type) [Fintype Y] [Nonempty Y] (E₀ : Env Z R), Tabled E₀ all → Tabled (Core.beside E₀ (outerHash X V Y)) all

end Vrf.Ring
