import Vrf.Symmetric.ManyQuantum.Statement.Ascon
import Vrf.Symmetric.Statement.CrateIdeal
import Vrf.Symmetric.ManyPredict.Statement
import Vrf.Vole.Statement.QuantumDerived
/-! # Coins derived from the offset, against quantum queries, for many owners

In lean.py the salt and the output are hashes of the value, and the coins are a hash of the salt and the offset. As for the crate
(Statement/CrateQuantum.lean), δ is bounded by a game of prediction with tests and checks, and loses 4 d + 1 under a root. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vole Qrom Quantum Fintype
open Vrf.Core hiding Played
open Nizk (rom)
variable {Q G Z K Y M : Type} {A : Q → Type} {RG : G → Type} {V : Z → Type} {RM : M → Type}

/-- A test names an owner and an offset, and gives that owner's key if it is right. -/
def Keyed.sees (C : Keyed Q A K) (m : ℕ) (o : Option ((Fin m → C.Key) × Unit)) (g : Fin m × K) : Option C.Key :=
  o.bind fun k => if g.2 = C.offset (k.1 g.1) then some (k.1 g.1) else none
/-- **The owners in the game of prediction,** with tests of offsets and checks of values, both in superposition. -/
abbrev Keyed.probedAny (C : Keyed Q A K) (m : ℕ) := Ideal.probedBy (C.crowd m) (C.sees m)
abbrev Told.Entry (D : Told RG V) (m : ℕ) := Fin m × D.F.In
abbrev Told.Guess (D : Told RG V) (m : ℕ) := D.Entry m × D.F.Val
abbrev Told.Point (D : Told RG V) := (D.F.PK × D.F.In) × D.F.Val
namespace Told.Named
variable {D : Told RG V} (N : D.Named) (m : ℕ) (Y)
abbrev Call := ((G ⊕ Z) ⊕ D.Point) ⊕ (N.outputsAny m Y).Ask
abbrev Said : N.Call Y m → Type := Two (Two (Two RG V) fun _ => Y) (N.outputsAny m Y).Reply
/-- An attacker that makes further calls, such as those of a permutation. -/
abbrev Caller (RM : M → Type) := Attacker (Fin m → D.F.PK) (N.Call Y m ⊕ M) (Two (N.Said Y m) RM) Prop
/-- The simulator, which runs the owners and sets H′ at opened values. -/
def honestly : (N.outputsAny m Y).Sim := Normal.toScheme (Normal.honest
  (Normal.scheme.valued N.scheme (N.users m) fun _ _ _ => Hop.noDraw_map _
    (Hop.noDraw_via (Hop.noDraw_map _ (D.F.plain.2.1 ..)) fun _ => Hop.noDraw_call _)) Y id Normal.named)
/-- The inner calls of the reduction: oracles, the opening of an entry, which gives its value and proof, and a check of a value. -/
abbrev Inner : (G ⊕ Z) ⊕ D.Entry m ⊕ D.Guess m → Type := Two (Two RG V) (Two (fun _ => D.F.Val × Option N.P) fun _ => Bool)
variable {m Y} (salted : Z → Option D.R.St) (pk : Fin m → D.F.PK) (t : D.Point ⊕ D.Entry m → Y)
/-- The attacker's calls, after the entries L were opened. The table t holds H′ and the outputs. -/
def front : (c : N.Call Y m) → List (D.Guess m) → Prog _ (N.Inner m) (N.Said Y m c × List (D.Guess m))
  | .inl (.inl c), L => (·, L) <$> call (R := N.Inner m) (.inl c)
  | .inl (.inr z), L => pure (t ((L.find? fun e => decide (((pk e.1.1, e.1.2), e.2) = z)).elim (.inl z) (.inr ·.1)), L)
  | .inr (.output e), L => pure (some (t (.inr e)), L)
  | .inr (.act (.prove i x _)), L => (fun r => ((r.2.map (r.1, ·), ()), ((i, x), r.1) :: L)) <$> call (R := N.Inner m) (.inr (.inl (i, x)))
  | .inr (.act (.corrupt _)), L => pure (none, L)
  | .inr (.peek p), _ => p.elim
/-- The guess at an unopened value that a call for a salt or for H′ makes. -/
def guess (L : List (D.Guess m)) (c : N.Call Y m) : Option (D.Guess m) :=
  let aim (z : D.Point) := (holder pk z.1.1).bind fun i => if ∀ e ∈ L, e.1 ≠ (i, z.1.2) then some ((i, z.1.2), z.2) else none
  match c with
  | .inl (.inl (.inr z)) => (salted z).bind fun s => aim (((D.back s).pk, (D.back s).x), (D.back s).y)
  | .inl (.inr z) => aim z
  | _ => none
/-- The attacker, watched, with its further calls passed on. -/
def watched (A : N.Caller Y m RM) : Prog _ (Two (N.Inner m) RM) (List (D.Guess m)) :=
  (watching (onward (N.front pk t)) (fun L => Sum.elim (N.guess salted pk L) fun _ => none)
    (fun g => left (call (R := N.Inner m) (.inr (.inr g)))) (A.tree pk) []).shadow (Unrolled.beside Cipher.unflag 0 A.start)
variable [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] (X : D.Mimic)
/-- The inner calls, answered by the simulator X behind the swap of names, and by the owners. -/
def back (d : Fin m → D.F.D) : (c : _) → X.σ → Prog _ (Two (Two RG V) (D.F.keyed.probedAny m).Reply) (N.Inner m c × X.σ) :=
  let up (c : G ⊕ Z) := left (R' := (D.F.keyed.probedAny m).Reply) (call c)
  let ask (c : (D.F.keyed.probedAny m).Ask) := right (R := Two RG V) (call c)
  fun | .inl c, l => (·, l) <$> (N.worldAny pk d c).via fun c => X.oracle up (ask <| .peek <| .inl ·) pk c l
      | .inr (.inl e), l => do
        let y := (← ask (.output e)).getD D.y₀
        (fun r => ((y, r.1.1.map (N.rc ·.2)), r.2)) <$> X.proof up (ask <| .peek <| .inl ·) pk d e y l
      | .inr (.inr g), l => (·, l) <$> ask (.peek (.inr g))
/-- **The predictor.** -/
def predictor [Fintype Y] [Nonempty Y] [Fintype (D.Point ⊕ D.Entry m)] (A : N.Caller Y m RM) (pk : Fin m → D.F.PK) :
    Prog _ (Two (Two (Two RG V) (D.F.keyed.probedAny m).Reply) RM) (List (D.Guess m)) := do
  let d ← left (left (reads pk)); let t ← sample (unif _)
  Prod.fst <$> (N.watched salted pk t A).serve (onward (N.back pk X d)) X.start
end Told.Named

namespace AsconVrf.Many
variable (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) (r : z.Sent)
/-- The simulator that draws the salt of a statement when its proof is asked for. -/
@[reducible] def anew : (whole In G c z (.derived r)).Mimic :=
  let L := lean In G c z (.derived r) 0; let h := anewHost (RG := Ans direct In) (hashedTells L.faker (L.tells _ L.faker)) r
  ⟨_, [], fun l x => Prod.fst <$> h (.hash x) l, fun s => h (.prove s ())⟩
def saltOf : Pt (rel In G.K) (lean In G c z (.derived r) 0).X → Option (St In) | .salt s r' => if r' = r then some s else none | _ => none
variable {In G c z r} [Fintype In] {m : ℕ} (A : (named In G c z (.derived r)).Caller Cipher.Dg m fun _ : Bool × Block => Block)
/-- The owners of the game of prediction, whose keys and values call the permutation. -/
abbrev probedOn (In : Type) {Z : Type} (V : Z → Type) (m : ℕ) := (keyedOn (V := V) direct In (·.elim)).probedAny m
/-- The predictor, in the order of the mode's games. -/
def predictorOn : (probedOn In (Hashes In G c z (.derived r) .hashed) m).Player (List ((Fin m × In) × Block)) := fun pk =>
  ((named In G c z (.derived r)).predictor (saltOf In G c z r) (anew In G c z r) A pk).via fun
    | .inl (.inl x) => left (left (call x)) | .inr a => left (right (call a))
    | .inl (.inr x) => right (call (R := (probedOn In (Hashes In G c z (.derived r) .hashed) m).Reply) x)
/-- The attacker that computes Ascon's permutation. -/
def computing : ((named In G c z (.derived r)).outputsAny m Cipher.Dg).Player Prop :=
  fun pk => (solve (both Ascon.P) (A.tree pk)).shadow A.start
/-- A claim on each attacker with q calls of oracles and of the permutation in d layers, h classical ones and n requests in all. -/
def EachCaller (C : ∀ (In : Type) [Fintype In] (G : Gadget) (c : ℕ) (z : Sizes) (r : z.Sent) (m : ℕ),
    (named In G c z (.derived r)).Caller Cipher.Dg m (fun _ : Bool × Block => Block) → (_q _d _h _n : ℕ) → Prop) : Prop :=
  ∀ (In : Type) [Fintype In] G c z r m (A : (named In G c z (.derived r)).Caller Cipher.Dg m fun _ : Bool × Block => Block) (q d h n : ℕ),
    A.Caps (Sum.elim Sum.isLeft all) 1 q d h → (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) → C In G c z r m A q d h n
/-- **lean.py's form.** The salt and the digests have M values or more, and p is the predictor's chance at Ascon's permutation. -/
def Derived : Prop := EachCaller fun In _ G c z r m A q d h n => ∀ M : ℝ, let L := lean In G c z (.derived r) 0
  G.Exact → Finite (Pt (S := L.S) L.R L.X) → 0 < M → M ≤ card z.Salt → M ≤ card z.D →
  let N := named In G c z (.derived r); let S := probedOn In (Hashes In G c z (.derived r) .hashed) m; let E := hashWorld In G c z
  let p := S.chance (beside E (.fixed (both Ascon.P))) (S.predicts (q + 1)) (predictorOn A)
  let x := 28 * √(q * d * n / M); let e := 14 * (h * n / M + n ^ 2 / M) + 2 * n * L.faker.stuck
  N.scheme.hashed Cipher.Dg = hashed In G c z (.derived r) ∧ (N.honestly Cipher.Dg m).Still (fun _ => unif _) 3 ∧
  (N.honestly Cipher.Dg m).delta (Normal.world E _ (unif _)) (fun _ => unif _) (computing A) ≤
    √(4 * d + 1) * (√(p + e) + x) + m / 2 ^ 128 + twinErr m
/-- The predictor is one circuit with 3 q slots in 3 d layers. A slot makes one call of the permutation, test or check, and one hash
to a point or check. It asks for n values. -/
def DerivedLifts : Prop := EachCaller fun In _ G c z r m A q d h n => let S := probedOn In (Hashes In G c z (.derived r) .hashed) m
  Played S.mark onP 1 (3 * q) (3 * d) (2 * h) (predictorOn A) ∧
  ∀ pk, Counted S.mark onChecksAny 1 (3 * q) (3 * d) (2 * h + 2 * n + m) (predictorOn A pk) ∧ Law.Calls requests (predictorOn A pk) n
/-- **The figure.** With an ideal permutation in the game, the predictor's chance is about 99 W/2^128, where W counts requests as rounds.
The main term of Derived then stays below 1/2 up to W = 2^119/(4 d + 1), for 2^28 owners with inputs of 32 bytes,
where key search reaches 1/2 at 2^127. -/
def DerivedIdeal : Prop := EachCaller fun In _ G c z r m A q d h n => let S := probedOn In (Hashes In G c z (.derived r) .hashed) m
  let W := work q (max d (n + 2 : ℕ)) (h + n + m + 1 : ℕ); n + m < 2 ^ 64 → W ≤ 2 ^ 124 →
  let p := S.chance (idealWorld direct In (.random Pt.law)) (S.predicts (q + 1)) (predictorOn A)
  p ≤ (√(99 * W / 2 ^ 128) + √((W / 2 ^ 134) ^ 4 + 1 / 2 ^ 61)) ^ 2 + m * card In / 2 ^ 320 ∧
  ∀ s : ℝ, s ≤ 1 / 2 ^ 128 → m * card In ≤ 2 ^ 284 → 4 * d + 1 ≤ 2 ^ 28 → (4 * d + 1) * W ≤ 2 ^ 119 →
    √(4 * d + 1) * (√(p + (14 * (h * n / 2 ^ 256 + n ^ 2 / 2 ^ 256) + 2 * n * s)) + 28 * √(q * d * n / 2 ^ 256)) ≤ 1 / 2
end AsconVrf.Many
end Vrf.Symmetric
