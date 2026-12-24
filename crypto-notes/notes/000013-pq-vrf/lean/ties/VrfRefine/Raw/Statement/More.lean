import VrfRefine.Raw.Statement.Games
/-! # Committees, grades, ideal games and finer counts -/
noncomputable section
namespace VrfRefine.Raw
open Classical Common Quantum Vrf.Core Vrf.Qrom
variable {S Q : Type} {B : S → Type} {R : Q → Type} (h : (x : Q) → Prog S B (R x)) {n : ℕ}

@[reducible] def threshold (T : Threshold Q R n) : Threshold S B n := { T with
  toVerifier := T.toVerifier.via h, setup := T.setup.via h, step := fun i s w m => (T.step i s w m).via h,
  use := fun c w m => (T.use c w m).via h, vote := fun s w x => (T.vote s w x).via h,
  valid := fun p k i x v => (T.valid p k i x v).via h, combine := fun p k x v => (T.combine p k x v).via h }
/-- The two committees have states of one shape. -/
def state {T : Threshold Q R n} (s : (threshold h T).State) : T.State := ⟨s.st, s.world, s.acts, s.bad⟩
def rules {T : Threshold Q R n} (ρ : T.Rules) : (threshold h T).Rules :=
  ⟨fun s k x => (ρ.truth (state h s) k x).via h, ρ.quorum, ρ.shows, ρ.may⟩
/-- **Committees.** -/
def Thresholds : Prop := AllExact fun {_ Q _ R} b E F => ∀ n (T : Threshold Q R n) (ρ : T.Rules),
  let ρ' := rules b.read ρ; let P := Threshold.system ρ; let P' := Threshold.system ρ'
  (∀ due A, P'.chance E (Threshold.unkeyed ρ' due) A = P.chance F (Threshold.unkeyed ρ due) (b.turn A)) ∧
  (∀ A, P'.chance E (Threshold.differs ρ') A = P.chance F (Threshold.differs ρ) (b.turn A)) ∧
  (∀ due A, P'.chance E (Threshold.mutes ρ' due) A = P.chance F (Threshold.mutes ρ due) (b.turn A)) ∧
  (∀ e A, P'.chance E (Threshold.stalls ρ' e) A = P.chance F (Threshold.stalls ρ e) (b.turn A)) ∧
  (∀ A, P'.chance E (Threshold.lies ρ') A = P.chance F (Threshold.lies ρ) (b.turn A)) ∧
  (∀ A, P'.chance E (Threshold.parts ρ') A = P.chance F (Threshold.parts ρ) (b.turn A)) ∧
  (∀ m A, P'.chance E (P'.predicts m) A = P.chance F (P.predicts m) (b.turn A)) ∧ (∀ A, P'.real E A = P.real F (b.turn A)) ∧
  ∀ μ A, P'.pseudorandom E μ A = P.pseudorandom F μ (b.turn A)
/-- Honest programs keep their laws, so the limits of the grades pass, and so does prediction in time. -/
def Honest : Prop := AllExact fun {_ Q _ R} b E F => (∀ (α : Type) (p : Prog Q R α), E.law (p.via b.read) = F.law p) ∧
  (∀ (T : System Q R), (system b.read T).checked = system b.read T.checked ∧ (system b.read T).guessing = system b.read T.guessing ∧
    ∀ A, (system b.read T).guessing.chance E (system b.read T).foretells A = T.guessing.chance F T.foretells (b.turn A)) ∧
  ∀ (T : Scheme Q R) (plain : ∀ x, NoDraw (b.read x)), (T.Stateless → (T.via b.read).Stateless) ∧
    (∀ M δ, T.Gapped F M δ → (T.via b.read).Gapped E (menu plain M) δ) ∧
    ∀ (Y : Type) (list : T.Out → Finset Y) M η δ L, T.Listed F list M η δ L → (T.via b.read).Listed E list (menu plain M) η δ L
/-- The other games as code. The ideal games on strings are those of the model at the reduction, read through the bridge. -/
def Ideals : Prop := All fun {_ Q _ R} b =>
  (∀ (T : Verifier Q R) m N χ last, Passes (T.late (m := m) (N := N) χ last) ∧
    (T.via b.read).late χ (fun f p => (last f p).via b.read) = through b.read (T.late χ last)) ∧
  (∀ (T : System Q R) (M : T.Sim) μ A, Same (((b.sim M).game μ).run A ()) (((M.game μ).run (b.turn A) ()).via b.read)) ∧
  ∀ (T : Ring Q R) n, (∀ y A i, Same ((T.side n y).run (b.turn A) i) (b.turn (((ring b.read T).side n y).run A) i)) ∧
    ∀ (M : T.Blind n) μ, (∀ A, Same (((b.blind M).game μ).run A ()) (((M.game μ).run (b.turn A) ()).via b.read)) ∧
      ∀ j k l r, b.Still k l → (∀ x, Law.Plain all (b.read x) r) → 1 ≤ j → 1 ≤ r → M.Still μ j → (b.blind M).Still μ (l * j * r)
/-- A loss passes beside a further environment, and to a judge with n₁ marked calls. -/
def Losses : Prop := All fun {S Q B R} b => ∀ E F (m : S ⊕ Q → Bool) n ε, b.Within E F m n ε →
  (∀ (C : Type) (RC : C → Type) (O : Env C RC), (b.beside RC).Within (beside E O) (beside F O)
    (Sum.elim (onBelow (m ∘ .inl)) (onBelow (m ∘ .inr))) n ε) ∧
  ∀ (α : Type) (A : Unit → Prog S B α) (f : α → Prog Q R Prop) n₀ n₁, n₀ + n₁ ≤ n → Law.Calls (m ∘ .inl) (A ()) n₀ →
    (∀ a, Law.Calls (m ∘ .inr) (f a) n₁) → |E.Pr (A () >>= fun a => (f a).via b.read) - F.Pr (b.layer.run A () >>= f)| ≤ ε
/-- **Counts for each oracle, and requests in superposition.** a marks the requests that may be in superposition, and c those that count.
The circuit A.through L has the slots and layers of A. The attacker behind Played is not named, and counts queries alone. -/
def Marked : Prop := All fun {S Q B R} b => ∀ (I C α : Type) (RC : C → Type) (m' : S → Bool) (m : Q → Bool) (a c : C → Bool) k l,
  (b.Costs m' m k → (b.beside RC).Costs (Sum.elim m' c) (Sum.elim m c) (max k 1)) ∧ (b.Still k l →
    let L : Layer I (Two B RC) α I (Two R RC) α := (b.beside RC).layer; let mark := Sum.elim (Sum.elim all a) fun _ : b.Z => true
    (∀ (A : Attacker I _ (Two B RC) α) q d h, A.Caps (Sum.elim all a) 1 q d h →
      (A.through L).Within mark (Law.Plain mark · (max l 1)) q d (max l 1 * h) ∧ ∀ i, Same (L.run A.shadow i) (aside b.ζ ((A.through L).shadow i))) ∧
    ∀ [Nonempty α] [∀ s, Nonempty (B s)] [∀ y, Nonempty (RC y)] [∀ x, Finite (R x)], (∀ y, a y → Finite (RC y)) → (∀ y, c y → a y) →
      b.Costs m' m k → ∀ j q d h (A : I → Prog _ (Two B RC) α), Played (Sum.elim all a) (Sum.elim m' c) j q d h A →
        Played (Sum.elim all a) (Sum.elim m c) (j * max k 1) q d (max k 1 * h) (b.turn A))
end VrfRefine.Raw
