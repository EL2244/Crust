import Vrf.Ring.Quantum.Statement.Tables
/-! # Extraction against quantum queries, and parts 1 and 2 for a verifier that holds a root

The extractor reads no list of queries. It inverts the commitments of the first message, by one inverse call for each leaf, sums
the groups and reads a witness. The attacker has no inverse calls. The named programs have them, as part of their side world. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom
open Quantum (Tabled)

/-- Oracles whose calls are answered by programs on the oracles of `E`. -/
def answeredBy {Q G : Type} {R : Q → Type} {RG : G → Type} (E : Env G RG) (r : (x : Q) → Prog G RG (R x)) : Env Q R :=
  ⟨E.σ, E.start, fun x s => lawWith E.answer (r x) s⟩

/-! ## Stray paths and collisions, beside a side world -/
section
variable {W : Ideal.World} {K A V G : Type} {RG : G → Type}
/-- **ε_stray:** a path from an unlisted key, under the true root of a ring that the program chose. -/
def qstray (T : Members W V) (E : Env G RG) (B : Prog (W.Z ⊕ G) (Two W.R RG) (Option (T.Ring × T.Path × V))) : ℝ := chanceBy W E fun ω =>
  (fun r => ∃ g p v, r = some (g, p, v) ∧ v ∉ T.keys g ∧ (T.opens ((T.root g).val ω) p v).val ω) <$> B
/-- **ε_coll:** two keys with one value at a label. -/
def qcoll (F : Fn W K A V) (E : Env G RG) (B : Prog (W.Z ⊕ G) (Two W.R RG) (Option (A × K × K))) : ℝ := chanceBy W E fun ω =>
  (fun r => ∃ a k k', r = some (a, k, k') ∧ k ≠ k' ∧ (F k a).val ω = (F k' a).val ω) <$> B
end

/-! ## The game -/
namespace Scheme
variable {W : Ideal.World} {K X M V Y N B G α : Type} {RG : G → Type}
/-- Inverse calls `I`, what each returns as a function of the proof system's oracles, and an extractor that makes such calls. -/
structure Opener (S : Scheme W K X M V) where
  (I : Type) (RI : I → Type)
  answer : (i : I) → Prog S.Z S.RZ (RI i)
  extract : S.St × S.C → S.Pf → Prog (S.Z ⊕ I) (Two S.RZ RI) (Option S.Wit)
variable {S : Scheme W K X M V} (O : S.Opener)
def Opener.expand : (c : S.Z ⊕ O.I) → Prog S.Z S.RZ (Two S.RZ O.RI c) | .inl z => call z | .inr i => O.answer i
/-- The proof system's oracles, with their inverse calls. -/
def Opener.world (E₀ : Env S.Z S.RZ) : Env (S.Z ⊕ O.I) (Two S.RZ O.RI) := answeredBy E₀ O.expand
/-- The proof is accepted, and the extractor gives no witness. -/
def Opener.misses (x : S.St × S.Pf) : S.Wide RG Prop := do
  let y ← S.full x.1
  let ok ← own (S.Γ.verify y x.2)
  let w ← own ((O.extract y x.2).via O.expand)
  pure (ok = true ∧ ¬ ∃ w' ∈ w, S.rel y w')
/-- **ε_ext:** the extractor misses one of the proofs that the attacker hands in. -/
def Opener.missed (E : Env G RG) (E₀ : Env S.Z S.RZ) (B : S.Wide RG (List (S.St × S.Pf))) : ℝ :=
  (S.wide E E₀).Pr (B >>= fun l => Core.anyOf l O.misses)
/-- **Extraction.** The attacker makes `q` queries in `d` layers and `h` classical ones to the proof system's oracles, and hands in `n` proofs. -/
def Opener.Extracts (E₀ : Env S.Z S.RZ) (b : (q d h n : ℕ) → ℝ) : Prop :=
  ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : S.Wide RG (List (S.St × S.Pf))) q d h n,
  Tabled E all → Counted all Sum.isRight 1 q d h B → Leaves (·.length ≤ n) B → O.missed E E₀ B ≤ b q d h n
/-- The extractor draws nothing and makes `a` calls of the oracles and `i` inverse calls. An inverse call is a function of the tables. -/
structure Opener.Plain (a i : ℕ) : Prop where
  (answer : ∀ c, NoDraw (O.answer c)) (extract : ∀ s π, NoDraw (O.extract s π))
  (hashes : ∀ s π, Law.Calls Sum.isLeft (O.extract s π) a) (inverses : ∀ s π, Law.Calls Sum.isRight (O.extract s π) i)

/-! ## The reductions -/
/-- The side world of the programs that extract: the proof system's oracles, their inverse calls and the outer hash. -/
abbrev Opener.Side (Y : Type) : (S.Z ⊕ O.I) ⊕ X × V → Type := Two (Two S.RZ O.RI) fun _ => Y
def Opener.side [Fintype Y] [Nonempty Y] (E₀ : Env S.Z S.RZ) : Env _ (O.Side Y) := Core.beside (O.world E₀) (outerHash X V Y)
abbrev Opener.Finder (Y : Type) := Prog (W.Z ⊕ (S.Z ⊕ O.I) ⊕ X × V) (Two W.R (O.Side Y))
def Opener.into : (c : (W.Z ⊕ S.Z) ⊕ X × V) → O.Finder Y (S.Hashes Y c)
  | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr z) => .ask (.inr (.inl (.inl z))) .ret | .inr a => .ask (.inr (.inr a)) .ret
/-- The extracted key and path, with the key's public key, if they are a witness. -/
def Opener.found (u : S.Sub) : O.Finder Y (Option (S.T.Ring × K × S.T.Path × V)) := do
  let s : S.St := ⟨← up (S.T.root u.ring).prog, u.x, u.m, u.v⟩
  let c ← up (S.inst s).prog
  let w ← own (up (O.extract (s, c) u.π))
  (w.filter fun w => decide (S.rel (s, c) w)).elim (pure none) fun w =>
    (fun pk => some (u.ring, S.key w, S.path w, pk)) <$> up (S.F (S.key w) none).prog
variable [Fintype K] [Nonempty K] (L : S.Listed)
/-- The attacker, and then the extractor on each claim. -/
def Listed.extracted (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) : O.Finder Y (List (S.T.Ring × K × S.T.Path × V)) :=
  A.via O.into >>= fun l => List.filterMap id <$> forEach (l.filterMap L.sub) O.found
/-- **The finder of stray paths** names the first extracted path whose key is not in the claim's ring. -/
def Listed.strayer (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) : O.Finder Y (Option (S.T.Ring × S.T.Path × V)) :=
  (fun f => (f.find? fun r => decide (r.2.2.2 ∉ S.T.keys r.1)).map fun r => (r.1, r.2.2)) <$> L.extracted O A
/-- **The finder of collisions** names two extracted keys with one public key. -/
def Listed.collider (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) : O.Finder Y (Option (Option X × K × K)) :=
  (fun f => ((f.product f).find? fun r => decide (r.1.2.1 ≠ r.2.2.1 ∧ r.1.2.2.2 = r.2.2.2.2)).map fun r => (none, r.1.2.1, r.2.2.1)) <$>
    L.extracted O A
/-- **The prover** hands in the claims' statements and proofs. -/
def Listed.prover (A : Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) : S.Wide (fun _ : X × V => Y) (List (S.St × S.Pf)) :=
  (A >>= fun l => forEach (l.filterMap L.sub) fun u =>
    (fun root => ((⟨root, u.x, u.m, u.v⟩ : S.St), u.π)) <$> up (up (S.T.root u.ring).prog)).via toWide
/-- Marks on a finder's calls: those of public oracles that `o` marks, those of the proof system's oracles, and the inverse calls. -/
def Opener.onWorld (o : W.Z → Bool) : W.Z ⊕ (S.Z ⊕ O.I) ⊕ X × V → Bool | .inl z => o z | _ => false
def Opener.onProof : W.Z ⊕ (S.Z ⊕ O.I) ⊕ X × V → Bool | .inr (.inl _) => true | _ => false
end Scheme

section Claims
open Scheme
/-- What parts 1 and 2 ask of the scheme. The ring has any form. -/
structure Rooted (W : Ideal.World) (K X M V : Type) where
  (S : Scheme W K X M V) (L : S.Listed) (O : S.Opener) (E₀ : Env S.Z S.RZ) (a i : ℕ)
  (plain : S.Plain) (opens : O.Plain a i) (tabled : Tabled E₀ all)
/-- **Parts 1 and 2.** The count needs no twin: the extracted keys name a collision. -/
def QRooted : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (T : Rooted W K X M V),
  let ε (A) := T.O.missed (outerHash X V Y) T.E₀ (T.L.prover A) + qstray T.S.T (T.O.side T.E₀) (T.L.strayer T.O A)
  let P := T.L.vrf Y; let E := T.S.upon T.E₀ Y
  (∀ A, P.wrong E (T.S.truth Y T.plain.F) A ≤ ε (A ()) + twin T.S.F (side T.E₀) (T.L.keysOf (A ())) ∧
    P.exceeds E A ≤ ε (A ()) + qcoll T.S.F (T.O.side T.E₀) (T.L.collider T.O (A ()))) ∧
  ∀ (N B : Type) (β : PMF B) (Φ : QGoal X V Y N B) (A : T.L.QOwner Y N B), let A' := Prod.fst <$> A.run β
    T.L.reaches T.E₀ β Φ A ≤ qtrial (side T.E₀) β Φ (T.L.player A) + ε A' + twin T.S.F (side T.E₀) (T.L.pairsOf A')
/-- The reductions keep the slots and layers. The prover adds no call of the proof system's oracles. For each of `n` claims the finders add
a root, the public data, a public key and one extraction. Their side world holds tables. -/
def RootedLifts : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (T : Rooted W K X M V)
    (A : Prog _ (T.S.Hashes Y) (List (T.L.vrf Y).Claim)) (j q d h n : ℕ), Leaves (·.length ≤ n) A →
  Tabled (T.O.side (Y := Y) T.E₀) all ∧ Leaves (·.length ≤ n) (T.L.prover A) ∧
  (Counted all onProof j q d h A → Counted all second j q d h (T.L.prover A) ∧
    Counted all T.O.onProof j q d (h + n * (T.a + T.i)) (T.L.strayer T.O A) ∧
    Counted all T.O.onProof j q d (h + n * (T.a + T.i)) (T.L.collider T.O A)) ∧
  ∀ o f i w r, T.S.Costs o f i w r → Counted all (onWorld o) j q d h A →
    Counted all (T.O.onWorld o) j q d (h + n * (r + i + f)) (T.L.strayer T.O A) ∧
    Counted all (T.O.onWorld o) j q d (h + n * (r + i + f)) (T.L.collider T.O A)
/-- **Parts 1 and 2 on a proof system with extraction at `b`,** where `st` bounds stray paths. The attacker makes `q` queries in `d` layers and
`h` calls to the proof system's oracles, and `q'`, `d'`, `h'` to H′. -/
def Rooted.Bounds {W : Ideal.World} {K X M V : Type} [Fintype K] [Nonempty K] (T : Rooted W K X M V) (b : (q d h n : ℕ) → ℝ)
    (Y : Type) [Fintype Y] [Nonempty Y] (st : T.O.Finder Y (Option (T.S.T.Ring × T.S.T.Path × V)) → ℝ) : Prop :=
  ∀ (q d h n : ℕ), let ε (A) := b q d h n + st (T.L.strayer T.O A); let P := T.L.vrf Y; let E := T.S.upon T.E₀ Y
  (∀ A, Core.Short n A → Counted all onProof 1 q d h (A ()) →
    P.wrong E (T.S.truth Y T.plain.F) A ≤ ε (A ()) + twin T.S.F (side T.E₀) (T.L.keysOf (A ())) ∧
    P.exceeds E A ≤ ε (A ()) + qcoll T.S.F (T.O.side T.E₀) (T.L.collider T.O (A ()))) ∧
  ∀ (N B : Type) (β : PMF B) (A : T.L.QOwner Y N B) (q' d' h' : ℕ) (p : ℝ), Leaves (·.length ≤ n) A →
    Counted first (Sum.elim onProof fun _ => false) 1 q d h A → Counted first onLast 1 q' d' h' A →
    let A' := Prod.fst <$> A.run β; let e := ε A' + twin T.S.F (side T.E₀) (T.L.pairsOf A')
    (∀ Φ, T.L.reaches T.E₀ β Φ A ≤ qtrial (side T.E₀) β Φ (T.L.player A) + e) ∧
    (∀ [Fintype X] [Fintype V] (j : ℕ) (x : Fin j → X) (D : Fin j → Finset Y), Injective x → (∀ i, ((D i).card : ℝ) ≤ p * Fintype.card Y) →
      T.L.reaches T.E₀ β (qhitsAll x D) A ≤ Core.work q' d' (h' + n + 1) * p ^ j + e) ∧
    ∀ (m c : ℕ) (input : B → X) (D : Said V N B → Finset Y) (η : ℝ), (∀ s, ((D s).card : ℝ) ≤ p * Fintype.card Y) →
      Core.Spread (β.map input) η → T.L.reaches T.E₀ β (qsteers m c input D) A ≤ c * p + √(Core.work q' d' (h' + n) * η) + e
def RootedBound : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (T : Rooted W K X M V) b st,
  T.O.Extracts T.E₀ b → (∀ B, qstray T.S.T (T.O.side (Y := Y) T.E₀) B ≤ st B) → T.Bounds b Y st
/-- A table has no stray path. -/
def QStrays : Prop := ∀ (W : Ideal.World) (V G : Type) (RG : G → Type) (E : Env G RG),
  ∀ N B, qstray (table W V N) E B = 0
end Claims

/-! ## The extractor of the model's proofs -/
section Model
open Vrf.Vole
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z St Wt Ky : Type} {V : Z → Type} (O : Ops R Z V)
/-- An inverse call names a salt, a leaf and a commitment. -/
abbrev Inverse := O.Salt × (Σ i, Idx (S.n i)) × S.Com
/-- It returns a seed with this commitment, if there is one. -/
def invertCom (c : Inverse O) : Prog Z V S.Seed :=
  (fun t => if h : ∃ s, (t s).1 = c.2.2 then h.choose else default) <$> Vole.all fun s => O.leaf c.1 c.2.1.1 c.2.1.2 s
/-- **The extractor** recovers the first message, inverts its commitments, and reads the string of each group at the first challenge. -/
def extractBy (U : Outer R St Wt Ky) (s : St) (π : Vole.Proof O) : Prog (Z ⊕ Inverse O) (Two V fun _ => S.Seed) (Option Wt) := do
  let σ ← up (O.salt (U.st s) π.sent)
  (← up (O.recover σ π)).elim (pure none) fun y => do
    let e ← allD fun x : Σ i, Idx (S.n i) => (call (R := Two V fun _ => S.Seed) (.inr (σ, x, y.1.1 x.1 x.2)) : Prog _ _ S.Seed)
    let t ← up (allD fun x : Σ i, Idx (S.n i) => O.leaf σ x.1 x.2 (e x))
    let c ← up (O.C.first (U.st s) σ y.1 π.later.m0 >>= O.C.one)
    pure ((Finset.univ.toList.filterMap fun i => U.read s π.later.m0 c.2 π.later.m1 π.later.msgs
      (groupString (fun i j => e ⟨i, j⟩) (fun i j => t ⟨i, j⟩) y.1.2.1 i)).find? (U.rel s))
end Model
section Table
open Vrf.Vole
def Setup.opener (S : Setup) (X M : Type) [Fintype X] (W₀ : Ideal.World) : (S.scheme X M W₀).Opener :=
  ⟨_, _, invertCom (S.whole X M).ops, extractBy _ (S.outer X M)⟩
/-- The number of leaves. -/
def leafCount (G : Gadget) : ℕ := ∑ i, 2 ^ (G.n i + 1)
/-- The bound on extraction from `n` proofs, where a verification makes `nv` calls: that of soundness. -/
def openErr (nv q d h n : ℕ) : ℝ := soundErr 4 (Core.work q d (h + n * nv + 1))
/-- **Extraction** for the Ascon table. -/
def WiredOpens : Prop :=
  ∀ (S : Setup) (X M : Type) [Fintype X] (W₀ : Ideal.World), S.Small →
    (S.opener X M W₀).Plain (S.nv X M) (leafCount S.G) ∧ (S.opener X M W₀).Extracts (.random Pt.law) (openErr (S.nv X M))
end Table

end Vrf.Ring
