import Vrf.Transparency.Quantum.Statement.ModesUse
import Vrf.Transparency.Quantum.Statement.Links
import Vrf.Transparency.Quantum.Statement.Audit
/-! # Theorem 2 and the audit where the attacker calls an ideal primitive

The attacker calls the primitive `C` in superposition, as one more family beside the oracles of the proofs. The proof system may
depend on the primitive, but its simulator does not read it. The list proof has no such form, since it needs a circuit. So these
claims show what the ideal values add up to, and that each reduction meets the budget of its value. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Fintype Labelling
variable {Ω C Q G X U Y Key Pub Z P S α : Type} {CA : C → Type} {A : Q → Type} {R : G → Type} {V : Z → Type} {N : ℕ}

/-- Calls to the primitive are answered from the table `g`: for a program, a front and an attacker. -/
def fix (g : (c : C) → CA c) (D : Prog (C ⊕ Q) (Two CA A) α) : Prog Q A α := D.via fun | .inl c => pure (g c) | .inr x => call x
def fixFront (g : (c : C) → CA c) (F : Front R X U Y Key Pub (Two CA V) P S N α) : Front R X U Y Key Pub V P S N α := F.via fun
  | .pass (.inr (.inl c)) => pure (g c) | .pass (.inr (.inr z)) => call (Back.pass (Sum.inr z)) | .pass (.inl x) => call (Back.pass (Sum.inl x))
  | .pub j l => call (Back.pub j l) | .label j l x => call (Back.label j l x) | .key j => call (Back.key j)
  | .prove s j j' l => call (Back.prove s j j' l)
def fixAttacker (g : (c : C) → CA c) (A : Attacker R X U Y Key Pub (Two CA V) P N) : Attacker R X U Y Key Pub V P N := A.via fun
  | .pass (.inr (.inl c)) => pure (g c) | .pass (.inr (.inr z)) => call (Call.pass (Sum.inr z)) | .pass (.inl x) => call (Call.pass (Sum.inl x))
  | .insert x => call (Call.insert x) | .lookup l => call (Call.lookup l) | .rotate => call Call.rotate | .steal j => call (Call.steal j)
  | .challenge x y => call (Call.challenge x y)
/-- Labellings that read the primitive by calls: `k` for a key and one for a label. Ideal generations do not read it. -/
structure Calling (CA : C → Type) (L : Ω → Labelling R U Y Key Pub) (tab : Ω → (c : C) → CA c) (k : ℕ) where
  (keygen : ℕ → Prog (C ⊕ G) (Two CA R) (Key × Pub)) (label : Key → Pub → U → Prog (C ⊕ G) (Two CA R) Y)
  (keygen_eq : ∀ ω j, fix (tab ω) (keygen j) = (L ω).keygen j) (label_eq : ∀ ω k p u, fix (tab ω) (label k p u) = pure ((L ω).label k p u))
  (same : ∀ ω ω', (L ω).fake = (L ω').fake ∧ (L ω).next = (L ω').next)
  (keygen_calls : ∀ j, Law.Calls Sum.isLeft (keygen j) k) (label_calls : ∀ k p u, Law.Calls Sum.isLeft (label k p u) 1)
section
variable {L : Ω → Labelling R U Y Key Pub} {tab : Ω → (c : C) → CA c} {k : ℕ} (O : Calling CA L tab k) (ω₀ : Ω)
  (T : Tester S (Key × Key) P V) (two : Bool) (t : ℕ)
abbrev Calls (CA : C → Type) (R : G → Type) (X U Y Key Pub : Type) (V : Z → Type) :=
  Prog (C ⊕ Tell ((G ⊕ X) ⊕ Z) X ⊕ Key) (Two CA (Two (Tell.Reply (Hashes R X U V) Y Pub) fun _ => Bool))
def raise (p : Prog (C ⊕ G) (Two CA R) α) : Calls CA R X U Y Key Pub V α :=
  p.via fun | .inl c => call (Sum.inl c) | .inr g => call (Sum.inr (Sum.inl (Tell.pass (Sum.inl (Sum.inl g)))))
/-- The back of the distinguisher, which makes the keys and labels of the other real generations by classical calls. -/
def Calling.back : (c : Back ((G ⊕ X) ⊕ C ⊕ Z) X S N) → Held X Y Key Pub N × T.σ × List (S × Fin N × Fin N) →
    Calls CA R X U Y Key Pub V (c.Reply (Hashes R X U (Two CA V)) Y Key Pub P × Held X Y Key Pub N × T.σ × List (S × Fin N × Fin N))
  | .pass (.inr (.inl c)), s => (·, s) <$> call (Sum.inl c)
  | .pass (.inr (.inr z)), s => right (Post.back (L ω₀) T two t (.pass (.inr z)) s)
  | .pass (.inl x), s => right (Post.back (L ω₀) T two t (.pass (.inl x)) s)
  | .pub j late, s => if source two t j late = .real then
      (fun k => (k.2, { s.1 with keys := Function.update s.1.keys j (some k) }, s.2)) <$> (s.1.keys j).elim (raise (O.keygen j)) pure
      else right (Post.back (L ω₀) T two t (.pub j late) s)
  | .label j late x, s => if source two t j late = .real then do
      let k ← (s.1.keys j).elim (raise (O.keygen j)) pure
      let u : U ← call (Sum.inr (Sum.inl (Tell.pass (Sum.inl (Sum.inr x))))); (·, s) <$> raise (O.label k.1 k.2 u)
      else right (Post.back (L ω₀) T two t (.label j late x) s)
  | .key j, s => right (Post.back (L ω₀) T two t (.key j) s)
  | .prove σ j j' l, s => right (Post.back (L ω₀) T two t (.prove σ j j' l) s)
def Calling.teller (F : Front R X U Y Key Pub (Two CA V) P S N α) : Calls CA R X U Y Key Pub V α :=
  Prod.fst <$> F.serve (O.back ω₀ T two t) (⟨fun _ => none, fun _ => none, fun _ => [], []⟩, T.start, [])
end
/-- **The distinguisher of Theorems 2 and 4, with calls to the primitive.** At each table it is `teller`. Calls to the primitive and
tests are bounded by the front's queries to the primitive and to the oracles of the proofs, with the calls for keys and labels. -/
def CallingTeller : Prop := ∀ (Ω C G X U Y Key Pub Z P S : Type) (CA : C → Type) (R : G → Type) (V : Z → Type) [∀ c, Nonempty (CA c)]
    [∀ g, Nonempty (R g)] [Nonempty U] [∀ z, Nonempty (V z)] [Nonempty Y] [Nonempty Pub] (N : ℕ) (L : Ω → Labelling R U Y Key Pub) tab k
    (O : Calling CA L tab k) (ω₀ : Ω) (T : Tester S (Key × Key) P V) (two : Bool) (t : ℕ) (F : Front R X U Y Key Pub (Two CA V) P S N Prop),
  let D := O.teller ω₀ T two t F
  (∀ ω, fix (tab ω) D = teller (L ω) T two t (fixFront (tab ω) F)) ∧ ∀ q d h a m n,
  (Fronts Sum.isRight q d h a m n F → Counted (Sum.elim all Prober.oracle) (Sum.elim all isTest) 1 q d (h + k * a + (k + 1) * m) D ∧
    Law.Calls (Sum.elim (fun _ => false) isLabel) D m) ∧
  (Fronts (· matches .inl (.inr _)) q d h a m n F →
    Counted (Sum.elim all Prober.oracle) (Sum.elim (fun _ => false) fun c => isInput c || isLabel c) 1 q d (h + m) D)

/-- The difference of the two games of Theorem 2. -/
def advantage [NeZero N] (L : Labelling R U Y Key Pub) {K : Type} (Γ : System L.rel V P K) (W : Env _ (Hashes R X U V)) (keep : Bool)
    (cut : List (Y × Y) → List (List (Y × Y))) (A : Attacker R X U Y Key Pub V P N) : ℝ :=
  W.Pr (L.real Γ (Prod.fst <$> stored keep (run cut false A))) - W.Pr (L.real Γ (Prod.fst <$> stored keep (run cut true A)))
/-- `q` queries in `d` rounds and `h` classical ones to all oracles and the primitive together, `l` lookups of at most `D` inputs, and
a directory that makes `m` labels and `n` proofs. -/
structure Spends [NeZero N] (cut : List (Y × Y) → List (List (Y × Y))) (A : Attacker R X U Y Key Pub V P N) (q d h l D m n : ℕ) : Prop where
  (queries : Queries all q d h A) (lookups : Law.Calls (· matches .lookup _) A l)
  (short : Law.Calls (fun | .lookup xs => D < xs.length | _ => false) A 0)
  (labels : ∀ b, Law.Calls onLabel (run cut b A) m) (proofs : ∀ b, Law.Calls onProve (run cut b A) n)
/-- **Theorem 2 for an ideal permutation,** with keys of 128 or 136 bits. Each label counts as a round. -/
def IdealAlternating : Prop := ∀ (X K S F Z Pf K' : Type) (V : Z → Type) [Field F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S]
    [Nonempty S] (inn out : K →+ F) (κ N : ℕ) [NeZero N]
    (Γ : (P : Equiv.Perm F) → System (Alternating.labelling (S := S) (Ideal.keyed inn out P)).rel V Pf K') T keep cut (E₀ : Env Z V) ε
    (A : Attacker _ X F F K _ (Two (fun _ : Bool × F => F) V) Pf N) (q d h l D m n : ℕ),
  κ = 128 ∨ κ = 136 → Ideal.Sized κ inn out → Whole E₀ → (∀ P, Hides (Γ P) T E₀ keep ε) → (∀ l, ∀ s ∈ cut l, s ⊆ l) →
  Spends cut A q d h l D m n → m ≤ 2 ^ 56 →
  |Ideal.ideally fun P => advantage _ (Γ P) (world (.random Alternating.keyLaw) (fun _ => unif F) E₀) keep cut (fixAttacker (both P) A)| ≤
    2 * ε q d h n + 2 * N * (4 / 2 ^ (320 - κ)) + 4 * N * modeFigure 1 (work q (max d (m + 1 : ℕ)) (h + D * l + N + 2 * m + 1 : ℕ))
/-- **Theorem 2 for an ideal cipher.** The oracles of the proofs do not read it. -/
def IdealBlock : Prop := ∀ (X K S B Z Pf K' : Type) (V : Z → Type) [AddCommGroup B] [Fintype B] [Fintype K] [Nonempty K] [Fintype S]
    [Nonempty S] (p : Block.Padding X B) (H : Env S fun _ => B) (N : ℕ) [NeZero N]
    (Γ : (E : K → Equiv.Perm B) → System (Block.labelling (S := S) E p).rel V Pf K') T keep cut (E₀ : Env Z V) ε
    (A : Attacker _ X B B K _ (Two (fun _ : K × Bool × B => B) V) Pf N) (q d h l D m n : ℕ),
  card K ≤ card B → Whole H → Whole E₀ → (∀ E, Hides (Γ E) T E₀ keep ε) → (∀ l, ∀ s ∈ cut l, s ⊆ l) → Spends cut A q d h l D m n →
  |Block.ideally fun E => advantage _ (Γ E) (world H (fun x => .pure (p.pad x)) E₀) keep cut (fixAttacker (fun z => both (E z.1) z.2) A)| ≤
    2 * ε q d h n + 2 * N * (10 / card B) + 4 * N * √(work q d (h + 2 * N + 3 * m : ℕ) / card K)

open Agreement in
/-- The audit in the mean `avg` over the primitive. `δ m` is the value for naming one of `m` public keys with two keys. -/
def IdealAudit {G₀ : Type} {R₀ : G₀ → Type} (CA : C → Type) (avg : (Ω → ℝ) → ℝ) (L : Ω → Labelling R₀ U Y Key Pub)
    (tab : Ω → (c : C) → CA c) (δ : (q d h m : ℕ) → ℝ) : Prop :=
  ∀ (G Pk D N Z P K : Type) (R : G → Type) (V : Z → Type) (pub : Pk → Pub) (T : Merkle.Tree Pk Y D N) (Γ : (ω : Ω) → System (L ω).rel V P K)
    (E : Env G R) (E₀ : Env Z V) ε (q d h m : ℕ), Nonempty P → Whole E → Whole E₀ →
  (∀ ω, Sound (Γ ω) E₀ ε ∧ ∀ s π, NoDraw ((Γ ω).verify s π)) → let W := beside E E₀
  (∀ B, Counted all all 1 q d h B → avg (fun ω => Twice.forks (L ω) pub T (Γ ω) W (fix (tab ω) B)) ≤
    ε q d h + δ q d h 1 + avg fun ω => W.Pr ((·.isSome) <$> Twice.collider T (fix (tab ω) B))) ∧
  ∀ B, T.Apart → Counted all all 1 q d h B → Leaves (·.e' < m) B → avg (fun ω => Run.forks (L ω) pub T (Γ ω) W (fix (tab ω) B)) ≤
    ε q d h + δ q d h m + avg fun ω => W.Pr ((·.isSome) <$> Run.collider T (fix (tab ω) B))
/-- **The audit for ideal primitives.** -/
def IdealAudits : Prop :=
  (∀ (K S F : Type) [Field F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S] [Nonempty S] (inn out : K →+ F) (κ : ℕ),
    Ideal.Sized κ inn out → κ ≤ 136 → IdealAudit (fun _ => F) Ideal.ideally (fun P => Alternating.labelling (S := S) (Ideal.keyed inn out P))
      both fun q d h m => work q d (h + 3 * m : ℕ) / 2 ^ (320 - κ)) ∧
  ∀ (X K S B : Type) [AddCommGroup B] [Fintype B] [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] (p : Block.Padding X B),
    card K ≤ card B → IdealAudit (fun _ : K × Bool × B => B) Block.ideally (fun E : K → Equiv.Perm B => Block.labelling (S := S) E p)
      (fun E z => both (E z.1) z.2) fun q d h m => 2 * work q d (h + 3 * m : ℕ) / card B
end Vrf.Transparency.Post
