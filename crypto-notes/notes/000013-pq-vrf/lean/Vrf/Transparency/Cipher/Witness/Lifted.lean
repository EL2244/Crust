import Vrf.Transparency.Cipher.Witness.Values
/-! # Pins on budgets, and the lifts at an attacker with one query in superposition -/
noncomputable section
namespace Vrf.Transparency.Post.Reading
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Fintype Pins
attribute [-simp] Threshold.Witness.Pg.pure_eq Threshold.Witness.call_bind Threshold.Witness.sample_bind

/-- Pin: what `advantage`, `Spends`, `Asks`, `Orders` and `Takes` say. -/
theorem spelled {G X U Y Key Pub Z P K S F Sh C Sd : Type} {R : G → Type} {V : Z → Type} {N : ℕ} [NeZero N] [Field F]
    (L : Labelling R U Y Key Pub) (Γ : System L.rel V P K) (W keep cut) (A : Attacker R X U Y Key Pub V P N)
    (A' : Anchored.Attacker X Key S F Sh C P Sd V N) (o o') (q d h l D m n : ℕ) :
    advantage L Γ W keep cut A = W.Pr (L.real Γ (Prod.fst <$> stored keep (run cut false A))) -
      W.Pr (L.real Γ (Prod.fst <$> stored keep (run cut true A))) ∧
    (Spends cut A q d h l D m n ↔ Queries all q d h A ∧ Law.Calls (fun | .lookup _ => true | _ => false) A l ∧
      Law.Calls (fun | .lookup xs => D < xs.length | _ => false) A 0 ∧ (∀ b, Law.Calls onLabel (run cut b A) m) ∧
      ∀ b, Law.Calls onProve (run cut b A) n) ∧
    (Asks o q d h A' ↔ Counted (fun | .pass _ => true | _ => false) (fun | .pass c => o c | _ => false) 1 q d h A') ∧
    (Takes L o' m n ↔ (∀ j, Law.Calls (fun g => o' (.inl (.inl g))) (L.keygen j) m ∧ Law.Calls (fun g => o' (.inl (.inl g))) (L.fake j) m) ∧
      ∀ x : X, (o' (Sum.inl (Sum.inr x) : (G ⊕ X) ⊕ Z)).toNat ≤ n) :=
  ⟨rfl, ⟨fun s => ⟨s.1, by convert s.2 using 2 with c, s.3, s.4, s.5⟩,
    fun s => ⟨s.1, by convert s.2.1 using 2 with c, s.2.2.1, s.2.2.2.1, s.2.2.2.2⟩⟩, by
    rw [Asks]; congr! 2 <;> first | rfl | (rename_i c; cases c <;> rfl), .rfl⟩

section
variable {G X U Y Key Pub C Z P : Type} {R : G → Type} {N : ℕ} [NeZero N]
/-- A program on oracles alone asks the back for one key, and for no label or proof. -/
theorem run_passes {V : Z → Type} {Q : Type} {A : Q → Type} (p : Prog Q A Prop) (e : Q → (G ⊕ X) ⊕ Z) (f : ∀ x, Hashes R X U V (e x) → A x) (cut b)
    (o : Back ((G ⊕ X) ⊕ Z) X _ N → Bool) (h : ∀ c, o (.pass c) = false) (h' : o (.pub 0 false) = false) :
    Law.Calls o (run (Y := Y) (Key := Key) (Pub := Pub) (P := P) cut b (p.via fun x => f x <$> call (Call.pass (e x)))) 0 := by
  refine ⟨by simp [h'], fun _ => Law.calls_map.2 ?_⟩
  rw [serve_via, Nat.zero_sub]
  refine calls_serve_zero (fun x s => ?_) p _
  exact ⟨by simp [h], fun _ => trivial⟩
end
/-- Witness: one query in superposition to the primitive meets `Spends`, and no budget with no round and one classical query. An attacker
with one call of each kind meets it with four labels and two proofs. -/
theorem spends :
    (let A : Attacker (fun _ : Empty => Unit) Bool Bool Bool Bool Bool (Two (fun _ : Bool × ZMod 2 => ZMod 2) fun _ : Empty => Unit) Bool 2 :=
      differ.via fun y => id <$> call (Call.pass (.inr (.inl (true, y))));
      Spends (fun l => [l]) A 1 1 0 0 0 0 0 ∧ ∀ q l D m n, ¬ Spends (fun l => [l]) A q 0 1 l D m n) ∧
    let A : Attacker (fun _ : Empty => Unit) (Fin 3) Bool Bool Bool Bool (Two (fun _ : Unit => Bool) fun _ : Empty => Unit) Bool 2 :=
      .ask (.insert 0) fun _ => .ask (.lookup [0]) fun _ => .ask .rotate fun _ => .ask (.steal 0) fun _ => .ask (.challenge 1 2) fun _ =>
        .ask (.pass (.inr (.inl ()))) fun v : Bool => .ret (v = true)
    Spends (fun l => [l]) A 0 0 1 1 1 4 2 := by
  refine ⟨?_, (Counted.classical ?_).mono zero_le_one le_rfl le_rfl le_rfl, ?_, ?_, fun b => ?_, fun b => ?_⟩
  · intro A
    have : Queries all 1 1 0 A ∧ ∀ q, ¬ Queries all q 0 1 A := differ_needs (Q := Call ((Empty ⊕ Bool) ⊕ (Bool × ZMod 2) ⊕ Empty) Bool 2) (A := Call.Reply (Hashes (fun _ : Empty => Unit) Bool Bool
        (Two (fun _ : Bool × ZMod 2 => ZMod 2) fun _ : Empty => Unit)) Bool Bool Bool Bool)
      (fun y => .ask (.pass (.inr (.inl (true, y)))) .ret) (fun
      | .pass (.inr (.inl c)) => call c.2 | .pass (.inl (.inr _)) => pure true
      | .insert _ | .challenge .. | .lookup _ | .rotate | .steal _ => pure none) _ _
      (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩) (fun x => by
        rcases x with ((x | _) | _ | x) | _ | _ | _ | _ | _
        exacts [x.elim, trivial, ⟨rfl, le_rfl, fun _ => trivial⟩, x.elim, trivial, trivial, trivial, trivial, trivial]) fun _ => rfl
    exact ⟨⟨this.1, calls_via_zero (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) differ, calls_via_zero (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) differ,
      fun b => run_passes _ _ _ _ b _ (fun _ => rfl) rfl, fun b => run_passes _ _ _ _ b _ (fun _ => rfl) rfl⟩, fun q _ _ _ _ s => this.2 q s.1⟩
  iterate 3 simp [Law.Calls, all]
  all_goals cases b <;> simp [run, Transparency.front, Prog.serve, call, bind, Prog.bind, pure, Functor.map, Law.Calls, onLabel, onProve,
    List.mapM, List.mapM.loop]

/-- Pin: the audit for an ideal permutation with keys of 136 bits, at a server with one quantum query to it. -/
theorem audit (K S F G Pk D N Z P K' : Type) [Field F] [AddCommGroup K] [Fintype F] [Fintype K] [Fintype S] [Nonempty S] (inn out : K →+ F)
    (z : Ideal.Sized 136 inn out) (R : G → Type) (V : Z → Type) (pub) (T : Merkle.Tree Pk F D N)
    (Γ : (π : Equiv.Perm F) → System (Alternating.labelling (S := S) (Ideal.keyed inn out π)).rel V P K') (E : Env G R) (E₀ : Env Z V) (ε)
    [Nonempty P] (hE : Whole E) (h₀ : Whole E₀) (hΓ : ∀ π, Sound (Γ π) E₀ ε ∧ ∀ s p, NoDraw ((Γ π).verify s p)) (B) (c : Counted all all 1 1 1 0 B) :
    (Ideal.ideally fun π => Agreement.Twice.forks _ pub T (Γ π) (beside E E₀) (fix (both π) B)) ≤ ε 1 1 0 + work 1 1 3 / 2 ^ 184 +
      Ideal.ideally fun π => (beside E E₀).Pr ((·.isSome) <$> Twice.collider T (fix (both π) B)) := by
  simpa using (idealAudits.1 K S F inn out 136 z le_rfl G Pk D N Z P K' R V pub T Γ E E₀ ε 1 1 0 0 ‹_› hE h₀ hΓ).1 B c

/-- Witness: key generation of the alternating VRF makes two hash calls and no fewer. With them the lifts hold at one query in
superposition, for the namer and the distinguisher. -/
theorem lifted (X K S F Z P K' : Type) [Field F] [Fintype F] [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] (V : Z → Type)
    [∀ z, Nonempty (V z)] (E : K → Equiv.Perm F) (N : ℕ) : let L := Alternating.labelling (S := S) E
    Takes (X := X) (Z := Z) L all 2 1 ∧ ¬ Takes (X := X) (Z := Z) L all 1 1 ∧
    ∀ (Γ : System L.rel V P K') (T : Tester _ (K × K) P V) keep two t (B : Front _ X F F K _ V P _ N Prop) a m n np ns,
      Fronts all 1 1 0 a m n B → Lawful Γ T np 0 ns → Counted all all 1 1 1 (2 * a + 3 * m + np * n) (namer L Γ Says.pubs keep B) ∧
        Counted Prober.oracle (toMark all true) 1 1 1 (2 * a + 3 * m + ns * n) (teller L T two t B) := by
  intro L
  have tk : Takes (X := X) (Z := Z) L all 2 1 := ⟨fun j => by
    constructor <;> simp [L, Alternating.labelling, Law.Calls, all, sample, call, bind, Prog.bind, pure], fun _ => le_rfl⟩
  have : ∀ g, Nonempty (Alternating.KeyHash S F g) := fun | .inl _ => ⟨(0 : F)⟩ | .inr _ => ⟨((1, 0) : Fˣ × F)⟩
  have : Nonempty (Alternating.Pub S F) := ⟨⟨true, Classical.arbitrary _, 0, 0, 1, 0⟩⟩
  refine ⟨tk, fun t => ?_, fun Γ T keep two t B a m n np ns f law => ?_⟩
  · simpa [L, Alternating.labelling, Law.Calls, all, sample, call, bind, Prog.bind, pure] using (t.1 0).1
  · have := ((lifts _ X _ _ _ _ Z P K' _ Prop _ V N L _ Γ T Says.pubs keep two t 1 1 0 a m n).2.2 B).2 all 2 1 f tk
    simpa using And.intro (this.1 np law.prove) (this.2.1 ns true law.simulate le_rfl)
/-- Pin: the distinguisher on entry keys keeps one query in superposition to the points of labels. -/
theorem liftedHidden (X Key S F Sh C Sd Z P : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Key] [Nonempty Key] [Fintype S]
    [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] (V : Z → Type) [∀ z, Nonempty (V z)] (c : Anchored.Cipher Key F Sh) (T keep dig le first hidden b)
    (A : Anchored.Attacker X Key S F Sh C P Sd V 2) (a u l ns : ℕ) (ho : Orders A a u l) (hs : ∀ s u, Law.Calls all (T.simulate s u) ns)
    (hA : Asks (fun x => Anchored.family x = .points) 1 1 0 A) :
    Counted Sum.isLeft (Sum.elim (fun x => Anchored.family x = .points) fun _ => true) 1 1 1 (4 * a)
      (sealer c T keep (Anchored.run c dig le (fun l => [l]) (fun l => [l]) first hidden b A)) := by
  have := (((hiddenLifts X Key S F Sh C Sd Z P V 2 c T keep dig le (fun l => [l]) (fun l => [l]) first hidden b a u l 1 ns A (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    ho).1 .points _ 1 1 0 (fun _ => rfl) hA).2 true hs)
  convert this using 1; simp; omega
end Vrf.Transparency.Post.Reading
