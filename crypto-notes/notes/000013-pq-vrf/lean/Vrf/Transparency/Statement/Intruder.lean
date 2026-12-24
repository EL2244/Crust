import Vrf.Transparency.Statement.Rotatable
import Vrf.Transparency.Statement.Planted
/-! # Privacy with planted labels (proofs.md, section 2)

An intruder that holds the current key may have the server insert the label of any value `u`. Labels are a bijection for every
key, so this is any label. The game is that of Theorem 2, with a gate before the front. -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core Fintype
section
variable {G X U Y Key Pub Z P α : Type} {R : G → Type} {V : Z → Type} {N : ℕ}

/-- The calls of Theorem 2, and `plant u`, which gets the label of `u`. -/
abbrev Intruder (R : G → Type) (X U Y Key Pub : Type) (V : Z → Type) (P : Type) (N : ℕ) :=
  Prog (Call ((G ⊕ X) ⊕ Z) X N ⊕ U) (Two (Call.Reply (Hashes R X U V) Y Key Pub P) fun _ => Option Y) Prop
/-- The number of the generation, whether its key was handed out, and the hashes of the inputs named so far. -/
structure Watch (U : Type) where
  (gen : ℕ) (held : Prop) (known : List U)
/-- For the front a planted value is an input of a second kind, which is its own hash. It is refused if the key is not held
(with `check`), or if it is the hash of an input that the attacker has named: that is the insertion of this input, for which
there is a call. It cannot be looked up or challenged, and rotations carry it like any entry. -/
def gate (check : Prop) : (c : Call ((G ⊕ X) ⊕ Z) X N ⊕ U) → Watch U →
    Prog (Call ((G ⊕ X ⊕ U) ⊕ Z) (X ⊕ U) N) (Call.Reply (Hashes R (X ⊕ U) U V) Y Key Pub P)
      (Two (Call.Reply (Hashes R X U V) Y Key Pub P) (fun _ => Option Y) c × Watch U)
  | .inl (.pass (.inl (.inl g))), s => (·, s) <$> call (Call.pass (Sum.inl (Sum.inl g)))
  | .inl (.pass (.inl (.inr x))), s =>
      (fun u : U => (u, { s with known := u :: s.known })) <$> call (Call.pass (Sum.inl (Sum.inr (Sum.inl x))))
  | .inl (.pass (.inr z)), s => (·, s) <$> call (Call.pass (Sum.inr z))
  | .inl (.insert x), s => do
      let u : U ← call (Call.pass (Sum.inl (Sum.inr (Sum.inl x))))
      (·, { s with known := u :: s.known }) <$> call (Call.insert (Sum.inl x))
  | .inl (.lookup xs), s => do
      let us : List U ← xs.mapM fun x => call (Call.pass (Sum.inl (Sum.inr (Sum.inl x))))
      (·, { s with known := us ++ s.known }) <$> call (Call.lookup (xs.map Sum.inl))
  | .inl .rotate, s => (fun r => (r, if r.isSome then { s with gen := s.gen + 1, held := False } else s)) <$> call Call.rotate
  | .inl (.steal j), s => (fun r => (r, { s with held := s.held ∨ j = s.gen ∧ r.isSome })) <$> call (Call.steal j)
  | .inl (.challenge x₀ x₁), s => (·, s) <$> call (Call.challenge (Sum.inl x₀) (Sum.inl x₁))
  | .inr u, s => if (check → s.held) ∧ u ∉ s.known then (·, s) <$> call (Call.insert (Sum.inr u)) else pure (none, s)
/-- The intruder behind the gate is an attacker in the game of Theorem 2. -/
def Intruder.gated (check : Prop) (A : Intruder R X U Y Key Pub V P N) : Attacker R (X ⊕ U) U Y Key Pub V P N :=
  Prod.fst <$> A.serve (gate check) ⟨0, False, []⟩

/-- The inputs hashed so far, with their answers. -/
def seen : (c : (G ⊕ X) ⊕ Z) → Hashes R X U V c → List (X × U) → List (X × U)
  | .inl (.inr x), u, T => (x, u) :: T | _, _, T => T
/-- The distinguisher names its planted values before the generation begins, by its first call for the public key or a label.
A value that is new differs from an answer to each input hashed so far. Later it asks for the labels of no other values. -/
def Early : Teller R (X ⊕ U) U Y Pub V α → List ((X ⊕ U) × U) → Prop
  | .ret _, _ => True
  | .draw _ k, T => ∀ c, Early (k c) T
  | .ask (.pass c) k, T => (∀ u, c = .inl (.inr (.inr u)) → .inr u ∈ T.map (·.1) ∨
      ∀ x, .inl x ∈ T.map (·.1) → ∃ v ≠ u, (.inl x, v) ∈ T) ∧ ∀ r, Early (k r) (seen c r T)
  | .ask c k, T => Law.Calls (fun c => decide (∃ u, c = .label (.inr u) ∧ .inr u ∉ T.map (·.1))) (.ask c k) 0
end

namespace Alternating
variable {X Z Key S F : Type} {V : Z → Type} [Field F] [Fintype F] [Fintype S] [Nonempty S]
/-- All hashes are random oracles. An input is hashed to a uniform `u`, and a planted value is its own hash. -/
def sown (ν : (z : Z) → PMF (V z)) : Env _ (Hashes (KeyHash S F) (X ⊕ F) F V) :=
  Transparency.world (.random keyLaw) (Sum.elim (fun _ => unif F) .pure) ν
/-- What the reduction fixes when the generation begins: the public key, the labels of the values named so far, and whether
it has failed. -/
structure Begun (S F : Type) [Field F] where
  (pub : Pub S F) (lab : F → F) (failed : Prop)
/-- The hash and the label of each input met so far, and the pairs that are left. -/
abbrev Rows (X F : Type) := (X → Option (F × F)) × List (F × F)
/-- The hash and the label of an input. A new input takes a pair, as in the reduction of Theorem 2. -/
def Begun.row (ω : Begun S F) : X ⊕ F → Rows X F → (F × F) × Rows X F
  | .inr u, t => ((u, ω.lab u), t.1, t.2.tail)
  | .inl x, t =>
    let w := t.2.headD 0
    let r := (t.1 x).getD (if ω.pub.odd then ((w.2 - ω.pub.β) / ω.pub.α, w.1) else ((w.1 - ω.pub.β) / ω.pub.α, w.2))
    (r, Function.update t.1 x (some r), t.2.tail)
abbrev Planter (X S F : Type) [Field F] (V : Z → Type) (m : ℕ) :=
  Prog (((((Bool × S) ⊕ (Bool × S) × F) ⊕ X ⊕ F) ⊕ Z) ⊕ Plant F m)
    (Two (Hashes (KeyHash S F) (X ⊕ F) F V) (Plant.Reply (m + 1)))
/-- Answers once the generation has begun. The hashes of the seed and of the public key are programmed. -/
def Begun.answer (ω : Begun S F) {m : ℕ} : (c : Tell _ (X ⊕ F)) → Rows X F →
    Planter X S F V m (c.Reply (Hashes (KeyHash S F) (X ⊕ F) F V) F (Pub S F) × Rows X F)
  | .pass (.inl (.inl (.inl g))), t =>
      if g = (ω.pub.odd, ω.pub.seed) then pure (ω.pub.h, t) else (·, t) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inl g))))
  | .pass (.inl (.inl (.inr g))), t => if g = ((ω.pub.odd, ω.pub.seed), ω.pub.c) then pure ((ω.pub.α, ω.pub.β), t) else
      (·, t) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inr g))))
  | .pass (.inl (.inr x)), t => pure ((ω.row x t).1.1, (ω.row x t).2)
  | .pass (.inr z), t => (·, t) <$> call (Sum.inl (Sum.inr z))
  | .pub, t => pure (ω.pub, t)
  | .label x, t => pure ((ω.row x t).1.2, (ω.row x t).2)
/-- The start of generation `j`, after queries with the given seeds and the hashes `T`. All values in `T` are planted, and the
first pair is `(H(seed), c)`. The reduction fails if the seed was queried, or if two inputs have one value. -/
def begin (j m : ℕ) (seeds : List S) (T : List ((X ⊕ F) × F)) : Planter X S F V m (Begun S F × Rows X F) := do
  let s ← sample (unif S)
  let U : Plant F m := (j.bodd, if h : (T.map (·.2)).toFinset.card ≤ m then ⟨_, h⟩ else ⟨∅, by simp⟩)
  let w : U.Reply (m + 1) ← call (Sum.inr U)
  let lab (u : F) : F := if h : u ∈ U.2.1 then w.2.1 ⟨u, h⟩ else 0
  pure (⟨⟨j.bodd, s, (w.2.2 0).2, (w.2.2 0).1, w.1.1, w.1.2⟩, lab, s ∈ seeds ∨ ∃ r ∈ T, ∃ r' ∈ T, r.1 ≠ r'.1 ∧ r.2 = r'.2⟩,
    fun x => (T.find? (·.1 = .inl x)).map fun r => (r.2, lab r.2), List.ofFn fun i : Fin m => w.2.2 i.succ)
/-- The seeds that were queried so far. -/
def seeds : (((Bool × S) ⊕ (Bool × S) × F) ⊕ X) ⊕ Z → List S → List S
  | .inl (.inl (.inl g)), l => g.2 :: l | .inl (.inl (.inr g)), l => g.1.2 :: l | _, l => l
def plantHost (j m : ℕ) : (c : Tell _ (X ⊕ F)) → (List S × List ((X ⊕ F) × F)) ⊕ Begun S F × Rows X F →
    Planter X S F V m (c.Reply (Hashes (KeyHash S F) (X ⊕ F) F V) F (Pub S F) ×
      ((List S × List ((X ⊕ F) × F)) ⊕ Begun S F × Rows X F))
  | .pass c, .inl t => (fun r => (r, .inl (seeds c t.1, seen c r t.2))) <$> call (Sum.inl c)
  | c, .inl t => do let b ← begin j m t.1 t.2; (fun r => (r.1, .inr (b.1, r.2))) <$> b.1.answer c b.2
  | c, .inr b => (fun r => (r.1, .inr (b.1, r.2))) <$> b.1.answer c b.2
/-- The reduction to the game with planted labels. It passes hashes on until the generation begins, and rejects if it fails. -/
def planter (j m : ℕ) (D : Teller (KeyHash S F) (X ⊕ F) F F (Pub S F) V Prop) : Planter X S F V m Prop :=
  (fun r => r.1 ∧ ∀ b, r.2 = .inr b → ¬ b.1.failed) <$> D.serve (plantHost j m) (.inl ([], []))

/-- **One generation with planted labels,** against `h` hashes of seeds and public keys, and `m` hashes or labels of inputs. The
reduction starts one generation, with at most `m` values and `m + 1` pairs. -/
def FreshPlanted : Prop := ∀ (X Z Key S F : Type) (V : Z → Type) [Field F] [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S]
    [Nonempty S] (E : Key → Equiv.Perm F) (ν : (z : Z) → PMF (V z)) (j m : ℕ)
    (D : Teller (KeyHash S F) (X ⊕ F) F F (Pub S F) V Prop),
  (∀ h : ℕ, Early D [] → Law.Calls (· matches .pass (.inl (.inl _))) D h →
    Law.Calls (fun | .pass (.inl (.inr _)) | .label _ => true | _ => false) D m →
    |(labelling E).fresh (sown ν) j D - planted (sown ν) E (planter j m D)| ≤ h / card S + m ^ 2 / card F) ∧
  Law.Calls Sum.isRight (planter j m D) 1 ∧ ∀ n, Law.Calls (· matches .pass _) D n → Law.Calls Sum.isLeft (planter j m D) n

/-- **Theorem 2 with planted labels,** for the alternating VRF. The run makes `h` hashes of seeds and public keys, and `m` hashes or
labels of inputs. Each of the 8N distinguishers plants early, and its reduction has the calls shown. -/
def Planting : Prop := ∀ (X Z Key S F P K : Type) (V : Z → Type) (N : ℕ) [NeZero N] [Field F] [Fintype F] [Fintype Key]
    [Nonempty Key] [Fintype S] [Nonempty S] (E : Key → Equiv.Perm F) (Γ : System (labelling (S := S) E).rel V P K)
    (read : K → Key × Key) (cut : List (F × F) → List (List (F × F))) (ν : (z : Z) → PMF (V z)) (εzk : ℕ → ℕ → ℝ)
    (g np nv ns q n h m : ℕ) (A : Intruder (KeyHash S F) X F F Key (Pub S F) V P N),
  let game (b : Bool) := run cut b (A.gated True)
  let D (b two test : Bool) (t : Fin N) :=
    (labelling E).teller Γ read Says.pubs two test t ((fun r => r.1 ∧ (two → r.2 = some t)) <$> game b)
  ¬ Γ.once → Γ.Lawful g np nv ns → Γ.Hides ν εzk → (∀ w, read (Γ.secret w) = w) → (∀ l, ∀ s ∈ cut l, s ⊆ l) →
  (∀ b, (game b).Fits q n ∧ Law.Calls (· matches .pass (.inl (.inl _))) (game b) h ∧
    Law.Calls (fun | .pass (.inl (.inr _)) | .label .. => true | _ => false) (game b) m) →
  |(sown ν).Pr ((labelling E).real Γ (Prod.fst <$> game false)) - (sown ν).Pr ((labelling E).real Γ (Prod.fst <$> game true))| ≤
    2 * (N + 1) * εzk (q + n * max np ns) n + 4 * N * (card Key / card F) + 8 * N * ((h + 2 * N) / card S + m ^ 2 / card F) +
    ∑ b, ∑ two, ∑ test, ∑ t : Fin N, |planted (sown ν) E (planter t m (D b two test t))| ∧
  ∀ b two test (t : Fin N), Early (D b two test t) [] ∧ Law.Calls Sum.isRight (planter t m (D b two test t)) 1 ∧
    Law.Calls Sum.isLeft (planter t m (D b two test t)) (h + 2 * N + m + (q + n * max np ns))
end Alternating

namespace Block
/-- Every block but the two reserved ones is an input. -/
def Padding.all {B : Type} {r₀ r₁ : B} (ne : r₀ ≠ r₁) : Padding {u // u ≠ r₀ ∧ u ≠ r₁} B :=
  ⟨Subtype.val, r₀, r₁, Subtype.val_injective, ne, Subtype.property⟩
/-- **Theorem 2 with planted labels,** for the AES form. Every label but the two blocks of the public key is the label of an
input, and the attacker may insert any input at any time. -/
def Planting : Prop := ∀ (Z Key S B P K : Type) (V : Z → Type) (N : ℕ) [NeZero N] [AddCommGroup B] [Fintype B] [Fintype Key]
    [Nonempty Key] [Fintype S] [Nonempty S] (E : Key → Equiv.Perm B) (r₀ r₁ : B) (ne : r₀ ≠ r₁),
  let L := labelling (S := S) E (.all ne)
  (∀ a k y, L.opens a k → y ≠ a.c₀ → y ≠ a.c₁ → ∃ x, L.label k a ((Padding.all ne).pad x) = y) ∧
  ∀ (Γ : System L.rel V P K) (read : K → Key × Key) (cut : List (B × B) → List (List (B × B))) (H : Env S fun _ => B)
    (ν : (z : Z) → PMF (V z)) (εzk : ℕ → ℕ → ℝ) (g np nv ns q n : ℕ)
    (A : Attacker (fun _ : S => B) {u // u ≠ r₀ ∧ u ≠ r₁} B B Key (Pub S B) V P N),
  let W := world H (.all ne) ν
  ¬ Γ.once → Γ.Lawful g np nv ns → Γ.Hides ν εzk → (∀ w, read (Γ.secret w) = w) → (∀ l, ∀ s ∈ cut l, s ⊆ l) →
  (∀ b, (run cut b A).Fits q n) →
  |W.Pr (L.real Γ (Prod.fst <$> run cut false A)) - W.Pr (L.real Γ (Prod.fst <$> run cut true A))| ≤
    2 * (N + 1) * εzk (q + n * max np ns) n + 4 * N * (card Key / (card B * (card B - 1))) +
    ∑ b, ∑ two, ∑ test, ∑ t : Fin N, |prp W (fun k x => pure (E k x)) (reduction (.all ne)
      (L.teller Γ read Says.pubs two test t ((fun r => r.1 ∧ (two → r.2 = some t)) <$> run cut b A)))|
end Block
end Vrf.Transparency
