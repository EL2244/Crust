import Vrf.Transparency.Main.Cascade
import Vrf.Transparency.Main.Changes
import Vrf.Transparency.Main.Histories
import Vrf.Transparency.Main.Trees
import Vrf.Transparency.Witness.Changes
/-! # Pins: the finders do not search, and the changed theorems hold beside oracles -/
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Common Vrf.Nizk Vrf.Core Merkle
/-- A suspect in the tree names only points that are hashed on a client's path or on the true path. -/
theorem against_pin {Pk Y D N : Type} (T : Tree Pk Y D N) (pk l pk' πs b) : b ∈ T.against pk l pk' πs ↔ ∃ π ∈ πs,
    let u := T.points pk' π; let v := T.points pk (T.path π.y T.bits l)
    (∃ a ∈ u, ∃ a' ∈ v, b = .clash a a') ∨ ∃ a, (a ∈ u ∨ a ∈ v) ∧ b = .zero a := by
  simp [Tree.against, suspects, eq_comm, List.mem_product, and_assoc, or_and_right, exists_or]
/-- The other lists name only keys that were extracted, points that were claimed, and these paths. -/
theorem suspects_pin {U Y Key Pub Pk D N P : Type} (T : Tree Pk Y D N) (o : Agreement.Run U Y Pub Pk D N P) (ks : List Key) :
    (∀ (pks : List Pk) p k k', .inl (p, k, k') ∈ Agreement.pairs (Y := Y) (D := D) (N := N) pks ks ↔ p ∈ pks ∧ k ∈ ks ∧ k' ∈ ks) ∧
    (∀ pks b, .inr b ∉ Agreement.pairs (Pk := Pk) (Y := Y) (D := D) (N := N) pks ks) ∧
    (∀ b, .inl b ∈ o.suspects T ks → b.2.1 ∈ ks ∧ b.2.2 ∈ ks) ∧
    ∀ b, .inr b ∈ o.suspects T ks → b ∈ T.against (o.pk o.e) (o.leaves o.e) o.a.1 [o.a.2] ∨
      b ∈ T.against (o.pk o.e') (o.leaves o.e') o.a'.1 [o.a'.2] := by
  refine ⟨by simp [Agreement.pairs], by simp [Agreement.pairs], ?_, by simp [Agreement.Run.suspects, Agreement.pairs]⟩
  rintro ⟨p, k, k'⟩; simp [Agreement.Run.suspects, Agreement.pairs]
theorem twice_pin {G₀ G U Y Key Pub Pk D N Z P K : Type} {R₀ : G₀ → Type} {R : G → Type} {V : Z → Type}
    (L : Labelling R₀ U Y Key Pub) (pub : Pk → Pub) (T : Tree Pk Y D N) (Γ : System L.rel V P K) (B : World R V _) :
    Agreement.Twice.finder L pub T Γ B = finder Γ B (·.proofs) (fun o w => Agreement.pairs [o.a.1] (keys w) ++
      (suspects (T.points o.a.1 o.a.2) (T.points o.a'.1 o.a'.2)).map .inr) (Agreement.Holds L pub T) := rfl
theorem cascade_suspects {Q D N : Type} {R : Q → Type} (S : Verifier Q R) (H) (T : Tree (List S.PK) S.In D N) (o : Cascade.Run S D N) :
    (∀ a b, .inl (a, b) ∈ o.suspects H T → a ∈ (o.claims H).map (·.1) ∧ b ∈ (o.claims H).map (·.1)) ∧
    ∀ b, .inr b ∈ o.suspects H T → b ∈ T.against (o.keys o.e) (o.leaves o.e) (o.a.1.map (·.1)) [o.a.2] ∨
      b ∈ T.against (o.keys o.e') (o.leaves o.e') (o.a'.1.map (·.1)) [o.a'.2] := by
  refine ⟨fun a b h => ?_, by simp [Cascade.Run.suspects]⟩
  simp only [Cascade.Run.suspects, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at h
  obtain ⟨⟨c, c'⟩, m, e⟩ := h
  cases e
  exact ⟨List.mem_map_of_mem (List.pair_mem_product.1 m).1, List.mem_map_of_mem (List.pair_mem_product.1 m).2⟩
theorem pointers_suspects {Pk X Salt C Y D N : Type} (T : Tree Pk Y D N) (o : Pointers.Fork Pk X Salt C Y D N) :
    (∀ a b, .inl (a, b) ∈ o.suspects T → (a.2.1, a.2.2.2.2) ∈ o.a.chain ∧ (b.2.1, b.2.2.2.2) ∈ o.a'.chain) ∧
    ∀ b, .inr b ∈ o.suspects T → b ∈ T.against o.pk o.leaves o.a.pk o.a.paths ∨ b ∈ T.against o.pk o.leaves' o.a'.pk o.a'.paths := by
  refine ⟨fun a b h => ?_, by simp [Pointers.Fork.suspects]⟩
  simp only [Pointers.Fork.suspects, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at h
  obtain ⟨r, m, e⟩ := h
  cases e
  exact List.of_mem_zip (List.fst_mem_of_mem_zipIdx m)
open Anchored in
theorem rooted_suspects {X Key S F Sh Ch C Sd A P N : Type} [Field F] [AddCommGroup Sh] {n} (c : Cipher Key F Sh) (H : Hash X S F C Sd) (ρ)
    (T : Tree (Pk S F) F F N) (ks) (o : Rooted X Key S F Sh C A P N n) (o' : Changed.Rooted X Key S F Sh Ch C A P N n) :
    (∀ b, .inl b ∈ o.suspects c H T ks → b ∈ o.toFork.suspects c H ks) ∧ (∀ b, .inr b ∈ o.suspects c H T ks →
      b ∈ T.against (o.g o.j).pk ((o.g o.j).leaves H o.e) o.pk o.paths ∨ b ∈ T.against (o.g o.j').pk ((o.g o.j').leaves H o.e') o.pk' o.paths') ∧
    (∀ b, .inl b ∈ o'.suspects c H ρ T ks → b ∈ o'.toFork.suspects c H ρ ks) ∧ ∀ b, .inr b ∈ o'.suspects c H ρ T ks →
      b ∈ T.against (o'.g o'.j).pk ((o'.g o'.j).leaves H o'.e) o'.pk o'.paths ∨
        b ∈ T.against (o'.g o'.j').pk ((o'.g o'.j').leaves H o'.e') o'.pk' o'.paths' := by
  simp [Rooted.suspects, Changed.Rooted.suspects]
/-- The points of a path are one for each level, the root, and at most two at the bottom. -/
theorem points_length {Pk Y D N : Type} (T : Tree Pk Y D N) (pk) (π : Merkle.Path Y D N) : (T.points pk π).length =
    (T.bits.zip π.sibs).length + 1 + if π.leaf.isSome then 2 else if π.other.isSome then 1 else 0 := by
  have : ∀ l, (T.climb π l).2.length = l.length + if π.leaf.isSome then 2 else if π.other.isSome then 1 else 0 := fun l => by
    induction l with
    | nil => unfold Tree.climb Tree.bottom; cases π.leaf <;> cases π.other <;> rfl
    | cons a l ih => simp only [Tree.climb, List.length_cons, ih]; omega
  simp only [Tree.points, List.length_cons, this]; omega
open Anchored in
/-- The anchored list names only extracted keys, the clients' keys and entries, and audited entries. -/
theorem anchored_suspects {X Key S F Sh C Sd A : Type} [Field F] [AddCommGroup Sh] {n} (c : Cipher Key F Sh) (H : Hash X S F C Sd) (ks)
    (g : Fin (n + 1) → Anchored.Gen S F Sh C A) (seen) :
    (∀ s k k', .key s k k' ∈ Anchored.suspects c H ks g seen → k ∈ ks ∧ k' ∈ ks) ∧
    (∀ p y r r', .seal p y r r' ∈ Anchored.suspects c H ks g seen → (∃ a ∈ seen, a.2 = r) ∧
      ((∃ a ∈ seen, a.2 = r') ∨ ∃ k ∈ ks, c.r k (H.points p y 0) = r')) ∧
    ∀ a b, .digest a b ∈ Anchored.suspects c H ks g seen → (∃ z ∈ seen, z.1 = a) ∧
      ((∃ z ∈ seen, z.1 = b) ∨ ∃ j, ∃ e ∈ (g j).entries, ((g j).pk, e) = b) := by
  simp only [Anchored.suspects, List.mem_append, List.mem_flatMap, List.mem_map, reduceCtorEq, and_false, exists_false, or_false, false_or]
  refine ⟨?_, ?_, ?_⟩
  · rintro s k k' ⟨j, -, ⟨a, b⟩, m, e⟩; cases e; exact List.pair_mem_product.1 m
  · rintro p y r r' ⟨a, m, z, h, e⟩; cases e; exact ⟨⟨a, m, rfl⟩, h⟩
  · rintro a b ⟨z, m, w, h, e⟩; cases e; exact ⟨⟨z, m, rfl⟩, h.imp_right fun ⟨j, _, e⟩ => ⟨j, e⟩⟩
/-- With nothing listed the finders print nothing, whatever breaks exist. -/
theorem finder_none {G X Y S W Z P K α Br : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V P K)
    (B : World RG V α) (l) (pok) (B' : World (Two RG fun _ : X => Y) V α) (holds : Br → Prop) :
    Leaves (· = none) (finder Γ B l (fun _ _ => []) holds) ∧ Leaves (· = none) (earlyFinder Γ pok B' l (fun _ _ => []) holds) :=
  ⟨Hop.leaves_map _ fun _ => rfl, Hop.leaves_map _ fun _ => rfl⟩
/-- The named finders read their lists and nothing else. -/
theorem finders_pin {Q D N Pk Salt C : Type} {R : Q → Type} (S : Verifier Q R) (H) (T : Tree (List S.PK) S.In D N) (B)
    (H' : Pointers.Hash Pk S.In Salt C S.Out D) (T' : Tree Pk S.Out D N) (B') :
    Cascade.finder H T B = (fun o => (o.suspects H T).find? (Cascade.Holds H T)) <$> B ∧
    Pointers.finder S H' T' B' = (fun o => (o.1.suspects T').find? (Pointers.Holds H' T')) <$> B' := ⟨rfl, rfl⟩
theorem wrappers_pin {X Key S F Sh C Sd A P K Z G N : Type} [Field F] [AddCommGroup Sh] {n : ℕ} {V : Z → Type} {R : G → Type}
    (c : Anchored.Cipher Key F Sh) (H : Anchored.Hash X S F C Sd) (T : Tree (Anchored.Pk S F) F F N) (Γ : System (c.rel (S := S)) V P K)
    (B : World (Anchored.Others R S F C A Sd) V (Anchored.Fork X Key S F Sh C A P n))
    (B' : World (Anchored.Others R S F C A Sd) V (Anchored.Rooted X Key S F Sh C A P N n)) :
    Anchored.finder c H Γ B = finder Γ (Anchored.challenged id B) (·.1.proofs) (fun r w => Anchored.suspects c H (keys w) r.1.g
      (r.1.a.rebuilt c H r.1.x (r.1.g r.1.j).pk ++ r.1.a'.rebuilt c H r.1.x (r.1.g r.1.j').pk)) (·.Holds c H) ∧
    Anchored.Rooted.finder c H T Γ B' = finder Γ (Anchored.challenged Anchored.Rooted.toFork B') (·.1.proofs)
      (fun r w => r.1.suspects c H T (keys w)) (Sum.elim (·.Holds c H) T.Holds) := ⟨rfl, rfl⟩
/-- The game of extraction hands the finder the keys of its two checks, and no more. -/
theorem extract_keys {G₀ G X U Y Key Pub Pk D N Z P K σ : Type} {R₀ : G₀ → Type} {R : G → Type} {V : Z → Type}
    (s : Extract.Setup R₀ X U Y Key Pub Pk N) (B : World (Extract.Hashes R X U Pk Y D N) V (Extract.Published Pk N P × σ)) (B') :
    Leaves (·.2.2.length ≤ 4) (Extract.game (K := K) s B B') := by
  unfold Extract.game
  refine Hop.leaves_bind (Hop.leaves_true _) fun ⟨⟨_, _⟩, _⟩ _ => Hop.leaves_bind (Hop.leaves_true _) fun r _ => ?_
  iterate 3 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
  refine Hop.leaves_bind (Hop.leaves_true _) fun r' _ => ?_
  show (keys (r.2.toList ++ r'.2.toList)).length ≤ 4
  cases r.2 <;> cases r'.2 <;> simp [keys]
open Anchored.Changed in
/-- Under the audited keys, agreement with paths is agreement without, also with marks. -/
theorem changed_rooted_agrees {X Key S F Sh Ch C Sd A P N : Type} [Field F] [AddCommGroup Sh] {n} (c : Anchored.Cipher Key F Sh)
    (H : Anchored.Hash X S F C Sd) (ρ) (o : Rooted X Key S F Sh Ch C A P N n) (e : o.pk = (o.g o.j).pk) (e' : o.pk' = (o.g o.j').pk) :
    o.Agrees c H ρ ↔ o.toFork.Agrees c H ρ := by unfold Rooted.Agrees; rw [e, e']; rfl
open Anchored.Changed in
/-- The bound with marks, written out for proofs that call a random oracle. -/
theorem changed_bound {X Key S F Sh Ch C Sd A P K O Br : Type} [Field F] [AddCommGroup Sh] [Fintype Ch] [Nonempty Ch] [Fintype Sd] [Nonempty Sd]
    {n} (c : Anchored.Cipher Key F Sh) (t : Test Ch F Sh) (H : Anchored.Hash X S F C Sd) (know : A → P × P) (links ε)
    (f : O → Fork X Key S F Sh Ch C A P n) (win sus) (holds : Br → Prop) (h : Bound c t H know links ε f win sus holds)
    (Γ : System (rel (S := S) c t) (fun _ : ℕ => Bool) P K) (E : Env ℕ fun _ => Bool) (ν q') (B : World (Others _ S F Ch C A Sd) _ O)
    (hq : Law.Calls (· matches .inl (.inr _)) B q') (a : ∀ z, Γ.set Γ.start z = none) (b : ∀ s π, NoDraw (Γ.verify s π)) :
    let W := rom (beside E (.random fun _ => unif _)) ν
    wins Γ W (challenged f B) (fun r => (f r.1).proofs) (fun r => (f r.1).Small links ∧ (f r.1).Knows H know ∧
      win r.1 ((f r.1).proofs.map (·.1)) r.2) ≤
    Γ.simExt W (earlyExtractor (pok H know) (challenged f B) fun r => (f r.1).proofs) + (q' + n) * ε + W.Pr ((·.isSome) <$>
      earlyFinder Γ (pok H know) (challenged f B) (fun r => (f r.1).proofs) (fun r w => sus r.1 (keys w)) holds) :=
  (h _ _ _ _ _ Γ E ν q' B (by convert hq using 2 with x; rcases x with (_ | _) | _ <;> rfl)).1 a b
open Extract in
/-- The bound for extraction, likewise. -/
theorem extract_bound {G₀ X U Y Key Pub Pk N D P K σ : Type} {R₀ : G₀ → Type} [Fintype N] [Nonempty N] (s : Setup R₀ X U Y Key Pub Pk N) (μ δ)
    (h : Bound s μ δ) (Γ : System s.L.rel (fun _ : ℕ => Bool) P K) (E : Env ℕ fun _ => Bool) (ν)
    (B : Nizk.World (Extract.Hashes _ X U Pk Y D N) _ (Published Pk N P × σ)) (B') (q q' : ℕ) (a : Law.Calls (· matches .inl (.inr _)) B q)
    (b : ∀ t d, Law.Calls (· matches .inl (.inr _)) (B' t d) q') :
    let W := rom (beside E (.random (R := Two (fun _ => U) fun _ => N) fun | .inl x => μ x | .inr _ => unif N)) ν
    W.Pr ((·.1.1) <$> Γ.ideal true (game s B B')) ≤ Γ.simExt W (game s B B') + W.Pr ((·.isSome) <$> Extract.finder s B B' Γ) +
      (q' + 1) * q * δ + (q ^ 2 + (q' + s.bits.length + 3) * (2 * q + 1)) / Fintype.card N := by
  have := (h _ _ _ _ _ _ _ _ Γ E ν B B').1 q q' ⟨by convert a using 2 with x; rcases x with (_ | _) | _ <;> rfl,
    fun t d => by convert b t d using 2 with x; rcases x with (_ | _) | _ <;> rfl⟩
  intro W; convert this using 6 <;> (rename_i x; cases x <;> rfl)
end Vrf.Transparency.Witness
