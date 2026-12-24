import Vrf.Transparency.Quantum.Statement.Hidden
import Vrf.Transparency.Quantum.Statement.Histories
import Vrf.Transparency.Quantum.Statement.Links
/-! # Pins for the games and lists behind the terms of the quantum bounds -/
noncomputable section
namespace Vrf.Transparency.Post.Wrappers
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom
section
open Labelling
variable {G X U Y Key Pub Z : Type} {R : G → Type} {V : Z → Type} (L : Labelling R U Y Key Pub) (j : ℕ)
/-- Pin: the game of one generation with tests, call by call, and the term for second keys. -/
theorem fresh_pin (E : Env ((G ⊕ X) ⊕ Z) (Hashes R X U V)) :
    (∀ D, Post.fresh L E j D = E.Pr (Prod.fst <$> D.serve (realGen L j) none) - E.Pr (Prod.fst <$> D.serve (idealGen L j) (none, []))) ∧
    (realGen (X := X) (V := V) L j = fun
      | .inl (.pass c), s => (·, s) <$> call c
      | .inl .pub, s => (fun k => (k.2, some k)) <$> left (left (L.key j s))
      | .inl (.label x), s => do
        let k ← left (left (L.key j s)); let u : U ← call (Sum.inl (Sum.inr x)); pure (L.label k.1 k.2 u, some k)
      | .inr k, s => pure (s.any (·.1 = k), s)) ∧
    (idealGen (X := X) (V := V) L j = fun
      | .inl (.pass c), s => (·, s) <$> call c
      | .inl .pub, s => (fun p => (p, some p, s.2)) <$> left (left (L.keyless j s.1))
      | .inl (.label x), s => do
        let p ← left (left (L.keyless j s.1)); (fun r => (r.1, some p, r.2)) <$> L.draw p x s.2
      | .inr _, s => pure (false, s)) ∧
    lonely L E j = E.Pr ((fun x => ∃ k k', k ≠ k' ∧ L.opens x.2 k ∧ L.opens x.2 k') <$> left (left (L.keygen j))) :=
  ⟨fun _ => rfl, by funext c s; rcases c with (_ | _ | _) | _ <;> rfl, by funext c s; rcases c with (_ | _ | _) | _ <;> rfl, rfl⟩
end
/-- Pin: the two worlds of hiding, call by call. -/
theorem gap_pin {G S W Z P K : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K) (T : Tester S W P V)
    (wit : S → Option W) :
    (∀ (E : Env (G ⊕ Z) (Two RG V)) B, gap Γ T E wit B =
      |E.Pr (B.via (proving Γ wit)) - E.Pr (Prod.fst <$> B.serve (T.host wit) (T.start, []))|) ∧
    (proving (RG := RG) Γ wit = fun
      | .other g => call (Sum.inl g)
      | .hash z => call (Sum.inr z)
      | .prove s _ => (wit s).elim (pure none) fun w => own (Γ.prove s w)) ∧
    (T.host (RG := RG) wit = fun
      | .other g, u => (·, u) <$> call (Sum.inl g)
      | .hash z, u => (·, u) <$> own (T.answer u.1 ((T.guess u.1 z).any fun x => x.1 ∈ u.2 ∧ wit x.1 = some x.2) z)
      | .prove s _, u => if (wit s).isSome then (fun r => (r.1, r.2, s :: u.2)) <$> own (T.simulate s u.1) else pure (none, u)) ∧
    (∀ u r z, T.answer u r z = (T.set u r z).elim (call z) pure) ∧
    ∀ B : Asker RG V S Unit P Prop, kept false B = B ∧ kept true B = Prod.fst <$> B.serve Vole.remember [] :=
  ⟨fun _ _ => rfl, by funext c; cases c <;> rfl, by funext c u; cases c <;> rfl, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
/-- Pin: the games on entry keys and on a permutation with tests. -/
theorem modes_pin {Q Pl Key F : Type} {A : Q → Type} [Fintype F] [Nonempty F] [Fintype Key] [Nonempty Key] (E : Env Q A)
    (pt : Pl → Prog Q A (Fin 4 → F)) (f : Key → F → F) :
    (∀ D : Prog (Q ⊕ Pl) (Two A fun _ => Option (Fin 4 → F)) Prop, sealing E pt f D = (
      let play (g : Pl → Prog Q A (Fin 4 → F)) := E.Pr (Prod.fst <$> D.serve (fun
        | .inl c, l => (·, l) <$> call c
        | .inr z, l => if z ∈ l then pure (none, l) else (fun v => (some v, z :: l)) <$> g z) [])
      play (fun z => do let h ← pt z; let k ← sample (unif Key); pure fun i => f k (h i)) - play fun _ => sample (unif _))) ∧
    ∀ D, Post.prp E f D =
      E.Pr (sample (unif Key) >>= fun k =>
        D.via fun | .inl y => call y | .inr (.inl x) => pure (f k x) | .inr (.inr k') => pure (k' = k)) -
      E.Pr (sample (unif (Equiv.Perm F)) >>= fun π =>
        D.via fun | .inl y => call y | .inr (.inl x) => pure (π x) | .inr (.inr _) => pure false) :=
  ⟨fun _ => rfl, fun _ => rfl⟩
open Anchored in
/-- Pin: the lists of Theorem 3 name only audited keys and entries, and entries that the clients rebuild. -/
theorem lists_pin {X Key S F Sh C Sd A P N : Type} [Field F] [AddCommGroup Sh] {n : ℕ} (c : Cipher Key F Sh) (H : Anchored.Hash X S F C Sd)
    (T : Merkle.Tree (Pk S F) F F N) (o : Rooted X Key S F Sh C A P N n) :
    let l := (o.a.rebuilt c H o.x (o.g o.j).pk ++ o.a'.rebuilt c H o.x (o.g o.j').pk).map (·.1)
    bound c H o.toFork = (List.finRange (n + 1)).map (fun j => (H.seed ((o.g j).pk.odd, (o.g j).pk.seed), (o.g j).pk.c)) ++
      l.map (fun a => (H.points a.1 a.2.1 1, a.2.2.t)) ∧
    clashes c H o.toFork = l ×ˢ (l ++ (List.finRange (n + 1)).flatMap fun j => (o.g j).entries.map ((o.g j).pk, ·)) ∧
    rootedClashes c H T o = (clashes c H o.toFork).map .inl ++ (T.against (o.g o.j).pk ((o.g o.j).leaves H o.e) o.pk o.paths ++
      T.against (o.g o.j').pk ((o.g o.j').leaves H o.e') o.pk' o.paths').map .inr ∧
    (∀ x k, Post.gives c x k ↔ c.E k x.1 = x.2) ∧ ∀ x, Clash H x ↔ x.1 ≠ x.2 ∧ H.digest x.1 = H.digest x.2 :=
  ⟨rfl, rfl, rfl, fun _ _ => .rfl, fun _ => .rfl⟩
open Agreement in
/-- Pin: the lists of the audit name only the public keys and paths of the output. -/
theorem audit_lists {G U Y Pub Pk D N Z P : Type} {R : G → Type} {V : Z → Type} (pub : Pk → Pub) (T : Merkle.Tree Pk Y D N)
    (B : World R V (Twice U Y Pub Pk D N P)) (B' : World R V (Run U Y Pub Pk D N P)) :
    Twice.namer pub B = (fun o => [pub o.a.1]) <$> B ∧ Run.namer pub B' = (fun o => (List.range (o.e' + 1)).map (pub ∘ o.pk)) <$> B' ∧
    Twice.collider T B = (fun o => (Merkle.suspects (T.points o.a.1 o.a.2) (T.points o.a'.1 o.a'.2)).find? T.Holds) <$> B ∧
    Run.collider T B' = (fun o => (T.against (o.pk o.e) (o.leaves o.e) o.a.1 [o.a.2] ++
      T.against (o.pk o.e') (o.leaves o.e') o.a'.1 [o.a'.2]).find? T.Holds) <$> B' := ⟨rfl, rfl, rfl, rfl⟩
end Vrf.Transparency.Post.Wrappers
