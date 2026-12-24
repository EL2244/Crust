import Vrf.Nizk.Statement.Sum
/-! # Systems side by side: the adversary against each part

The adversary against the part `i` runs the other parts itself. Their oracles are further calls for it. -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
variable {I G α : Type} {RG : G → Type} {S W Z P K : I → Type} {V : (i : I) → Z i → Type} {rel : (i : I) → S i → W i → Prop}
  (Γ : (i : I) → System (rel i) (V i) (P i) (K i))
def other {i j : I} (h : j ≠ i) (z : Z j) : (part V i).Rest := ⟨⟨j, z⟩, fun _ e => h (congrArg Sigma.fst e).symm⟩
/-- Code of the part `j`, as a program on the calls that are not those of the part `i`. -/
def away {i j : I} (h : j ≠ i) (p : Prog (Z j) (V j) α) : Prog (G ⊕ (part V i).Rest) (Two RG (Into.Rest.Val (part V i))) α :=
  p.via fun z => call (Sum.inr (other h z))
namespace Parts
abbrev Out (RG : G → Type) (V : (i : I) → Z i → Type) (i : I) := Two RG (Into.Rest.Val (part V i))
/-- The oracles of the other parts are random, as before. -/
abbrev env (E : Env G RG) (ν : (i : I) → (z : Z i) → PMF (V i z)) (i : I) := rom (rom E fun y : (part V i).Rest => ν y.1.1 y.1.2) (ν i)
def pair {A B : I → Type} (i : I) (x : (Σ i, A i) × Σ i, B i) : Option (A i × B i) := (pick i x.1).bind fun s => (pick i x.2).map (s, ·)
/-- Against soundness: the claim, if it is one for the part `i`, and else `d`. -/
def prover (i : I) (d : S i × P i) (B : World RG (All V) ((Σ i, S i) × Σ i, P i)) : World (Out RG V i) (V i) (S i × P i) :=
  (part V i).world ((fun x => (pair i x).getD d) <$> B)

/-! ## In the simulated world -/
section
variable (watch : Bool) (i : I)
def far {i j : I} (h : j ≠ i) : (c : (G ⊕ (part V i).Rest) ⊕ Z j) → Trier (Out RG V i) (V i) (S i) (W i) (P i) (K i) (Two (Out RG V i) (V j) c)
  | .inl g => call (Try.other g) | .inr z => call (Try.other (Sum.inr (other h z)))
/-- A call to the part `j` is passed on if `j = i`, and else answered from the state of that part. -/
def step (j : I) (c : Try (G ⊕ (part V i).Rest) (Z j) (S j) (P j)) (τ : (j : I) → (Γ j).State) :
    Trier (Out RG V i) (V i) (S i) (W i) (P i) (K i) (c.Reply (Out RG V i) (V j) (W j) (K j) × ((j : I) → (Γ j).State)) :=
  if h : j = i then by subst h; exact (·, τ) <$> call c
  else (fun r => (r.1, update τ j r.2)) <$> ((Γ j).idealHost watch c (τ j)).via (far h)
def relay : (c : Try G (Σ i, Z i) (Σ i, S i) (Σ i, P i)) → ((j : I) → (Γ j).State) →
    Trier (Out RG V i) (V i) (S i) (W i) (P i) (K i) (c.Reply RG (All V) (Σ i, W i) (Σ i, K i) × ((j : I) → (Γ j).State))
  | .other g, τ => (·, τ) <$> call (Try.other (Sum.inl g))
  | .hash ⟨j, z⟩, τ => step Γ watch i j (.hash z) τ
  | .simulate ⟨j, s⟩, τ => (fun r => (r.1.map (Sigma.mk j), r.2)) <$> step Γ watch i j (.simulate s) τ
  | .check ⟨j, s⟩ π, τ => (pick j π).elim (pure ((false, none), τ)) fun π =>
      (fun r => ((r.1.1, r.1.2.map (Sigma.mk j)), r.2)) <$> step Γ watch i j (.check s π) τ
  | .guesses, τ => pure ([], τ)
/-- Against simulation soundness (no watch) and extraction. -/
def trier (X : Trier RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) (Σ i, K i) α) :
    Trier (Out RG V i) (V i) (S i) (W i) (P i) (K i) (α × ((j : I) → (Γ j).State)) :=
  X.serve (relay Γ watch i) fun j => ⟨(Γ j).start, [], [], [], False, False⟩
end

/-! ## Against zero knowledge -/
/-- The requests served, the simulators' states, and the queries. -/
abbrev St := List ((Σ i, S i) × Σ i, W i) × ((i : I) → (Γ i).σ) × Log (All V)
def first : St Γ := ([], fun i => (Γ i).start, [])
section
variable (J : Finset I)
/-- The parts in `J` are simulated, and the others are real. -/
def asks (i : I) : (c : Ask G (Σ i, Z i) (Σ i, S i) (Σ i, W i)) → St Γ →
    Asker (Out RG V i) (V i) (S i) (W i) (P i) (c.Reply RG (All V) (Σ i, P i) × St Γ)
  | .other g, u => (·, u) <$> call (Ask.other (Sum.inl g))
  | .hash ⟨j, z⟩, u => (fun v => (v, u.1, u.2.1, ⟨⟨j, z⟩, v⟩ :: u.2.2)) <$> if h : j = i then by subst h; exact call (Ask.hash z) else
      (away h ((Γ j).patched (u.2.1 j) z)).via fun g => call (Ask.other g)
  | .prove ⟨j, s⟩ w, u => if (System.pi Γ).Admits u.1 ⟨j, s⟩ w then (pick j w).elim (pure (none, u)) fun w' =>
      if h : j = i then by subst h; exact (fun r => (r.map (Sigma.mk j), (⟨j, s⟩, w) :: u.1, u.2)) <$> call (Ask.prove s w') else
      if j ∈ J then (fun r => (r.1.map (Sigma.mk j), (⟨j, s⟩, w) :: u.1, update u.2.1 j r.2, u.2.2)) <$>
        (away h ((Γ j).simulate s (u.2.1 j))).via fun g => call (Ask.other g)
      else (fun r => (r.map (Sigma.mk j), (⟨j, s⟩, w) :: u.1, u.2)) <$> (away h ((Γ j).prove s w')).via fun g => call (Ask.other g)
      else pure (none, u)
/-- Acceptance, or a right guess in a simulated part. -/
def win (r : Prop × St Γ) : Prop :=
  r.1 ∨ ∃ x ∈ r.2.1, x.1.1 ∈ J ∧ ∃ z ∈ r.2.2.2, (x.1, (System.pi Γ).secret x.2) ∈ (System.pi Γ).guess r.2.2.1 z
end
/-- The earlier parts are simulated, and the later ones are real. -/
def asker [Fintype I] [LinearOrder I] (i : I) (B : Asker RG (All V) (Σ i, S i) (Σ i, W i) (Σ i, P i) Prop) :
    Asker (Out RG V i) (V i) (S i) (W i) (P i) Prop := let J := Finset.univ.filter (· < i); win Γ J <$> B.serve (asks Γ J i) (first Γ)
/-- The mark `o` on the calls that no part answers. -/
abbrev old (o : G → Bool) (i : I) : G ⊕ (part V i).Rest → Bool := Sum.elim o fun _ => false
end Parts
open Parts Vrf.Nizk.System in
/-- **Side by side the errors add,** each at the adversary against its part. That adversary keeps the counts, and calls the oracles of the
other parts once for each query and as often as the code that it runs. -/
def Laws.Adds : Prop := ∀ (I G α : Type) [Fintype I] [LinearOrder I] (RG : G → Type) (S W Z P K : I → Type) (V : (i : I) → Z i → Type)
  (rel : (i : I) → S i → W i → Prop) (Γ : (i : I) → System (rel i) (V i) (P i) (K i)) (ν : (i : I) → (z : Z i) → PMF (V i z))
  (E : Env G RG) (o : G → Bool) t np nv ns q n m k, let E' := rom E fun z : Σ i, Z i => ν z.1 z.2
  (∀ i, (Γ i).Lawful t np nv ns) →
  (∀ B (d : (i : I) → S i × P i), (pi Γ).sound E' B ≤ ∑ i, (Γ i).sound (env E ν i) (prover i (d i) B) ∧ ∀ i,
    (Law.Calls Sum.isRight B q → Law.Calls (Sum.elim Sum.isRight fun _ => true) (prover i (d i) B) q) ∧
    (Law.Calls (Sum.elim o fun _ => false) B k → Law.Calls (Sum.elim (old o i) fun _ => false) (prover i (d i) B) k)) ∧
  (∀ X : Trier RG _ _ _ _ _ α, (pi Γ).simSound E' X ≤ ∑ i, (Γ i).simSound (env E ν i) (trier Γ false i X) ∧
    (X.Quiet → (pi Γ).simExt E' X ≤ ∑ i, (Γ i).simExt (env E ν i) (trier Γ true i X)) ∧ ∀ watch i,
    (X.Fits q n m → (trier Γ watch i X).Fits q n m ∧ Law.Calls (Try.others Sum.isRight) (trier Γ watch i X) (q + ns * n + nv * m)) ∧
    (Law.Calls (Try.others o) X k → Law.Calls (Try.others (old o i)) (trier Γ watch i X) k)) ∧
  ∀ B, (pi Γ).slack E' B ≤ ∑ i, (Γ i).slack (env E ν i) (asker Γ i B) ∧ ∀ i,
    (B.Fits q n → (asker Γ i B).Fits q n ∧ Law.Calls (Ask.others Sum.isRight) (asker Γ i B) (q + max np ns * n)) ∧
    (Law.Calls (Ask.others o) B k → Law.Calls (Ask.others (old o i)) (asker Γ i B) k)
end Vrf.Nizk
