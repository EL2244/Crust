import Vrf.Hash.Delay.Main
/-! # Pins: the premises and the claims, written out -/
noncomputable section
namespace Vrf.Hash.Delay.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core
/-- The premises on a family ask for these clauses and no more. Asks alone count, and tips too may be in superposition. -/
def Premises : Prop := ∀ (X ι κ Y : Type) [Fintype ι] [Fintype Y] [Nonempty Y] (F : Family X ι κ Y) (ε δ : ℝ),
  (F.Ok ε δ ↔ (∀ n v v', (∀ j ∈ F.ins n, v j = v' j) → F.point n v = F.point n v') ∧
    (∀ i, F.hashed i → ∀ j ∈ F.ins (.inl i), F.rank j < F.rank i) ∧
    (∀ v n n', F.good v → F.Live n → F.Live n' → F.point n v = F.point n' v → n = n') ∧
    pr (unif (ι → Y)) (¬ F.good ·) ≤ ε ∧ F.Hidden (fun _ => True) δ) ∧
  (∀ calm, F.Hidden calm δ ↔ 0 ≤ δ ∧ ∀ S (w : ι → Y) x, pr (unif (ι → Y)) (fun u => let v i := if F.Known S i then w i else u i
    F.good v ∧ calm v ∧ ∃ n, F.Live n ∧ (∃ j ∈ F.ins n, ¬ F.Known S j) ∧ F.point n v = x) ≤ δ) ∧
  (∀ (x : X) (i : ι) (k : κ),
    [Call.ask x, .show i, .tip k].map (fun c => (c.asks, c.still)) = [(true, true), (false, false), (false, true)]) ∧
  (∀ i, F.Live (.inl i) ↔ F.hashed i) ∧ (∀ k, F.Live (.inr k)) ∧
  ∀ S i, F.Known S i ↔ i ∈ F.pub ∨ i ∈ S ∨ F.hashed i ∧ ∀ j ∈ F.ins (.inl i), F.Known S j
/-- The claims on families, for all programs, events and counts. -/
def Families : Prop := ∀ (X ι κ Y α : Type) [Fintype ι] [Fintype Y] [Nonempty Y] (F : Family X ι κ Y) (ε δ : ℝ), F.Ok ε δ →
  (∀ (p : Program (Call X ι κ) Y α) (E : Family.End ι Y α → Prop),
    (∀ j q d h : ℕ, Qrom.Counted Call.still Call.asks j q d h p →
      Close (pr (F.real p) E) (pr (F.ideal p) E) (2 * √(j * q * d * δ)) (h * δ + ε) ∧ ∀ calm δ', F.Hidden calm δ' →
        (∀ r, E r → calm r.2.2) → Close (pr (F.real p) E) (pr (F.ideal p) E) (2 * √(j * q * d * δ')) (h * δ' + ε)) ∧
    (∀ γ, (∀ a S w, pr (unif (ι → Y)) (fun u => E (a, S, mix (F.Known S) w u)) ≤ γ) → pr (F.ideal p) E ≤ γ) ∧
    ∀ (p' : Program X Y α) (sol : (X → Y) → (ι → Y) → ι → Y), (∀ g s, F.Solves g s (sol g s)) →
      (∀ g, fixed g p' = (unif (ι → Y)).bind fun s => fixed (F.table g (sol g s)) p) → random p' = (F.real p).map Prod.fst) ∧
  ∀ g s, ∃ v, (∀ i, v i = if F.hashed i then g (F.point (.inl i) v) else s i) ∧ fixed g (F.values s) = .pure v
/-- The claims on systems, for programs and for quantum attackers. -/
def Systems : Prop := ∀ (X ι Y : Type) (S : System X fun _ => Y) [Fintype ι] [Fintype Y] [Nonempty Y] [Fintype S.Out] [Nonempty S.Out]
  (Λ : Layout S ι) (ε δ : ℝ), Λ.F.Ok ε δ → Λ.Fits → Λ.sim.Still (fun _ => unif S.Out) 1 ∧
  (∀ (A : S.Player Prop) (h : ℕ), (∀ k, Law.Calls Sum.isLeft (A k) h) → Ideal Λ.sim A 0 (h * δ + ε)) ∧
  ∀ (A : Attacker S.Pub _ (Two (fun _ => Y) S.Reply) Prop) (q d h : ℕ), A.Caps Sum.isLeft 1 q d h →
    Ideal Λ.sim A.shadow (2 * √(q * d * δ)) (h * δ + ε) ∧ ∀ (C : S.Pub → Prop) δ', Λ.F.Hidden (fun v => C (Λ.pub v)) δ' →
      Ideal Λ.sim (fun k => (C k ∧ ·) <$> A.shadow k) (2 * √(q * d * δ')) (h * δ' + ε)

theorem premises : Premises := fun _ _ _ _ _ _ _ _ _ _ => ⟨⟨fun h => ⟨h.reads, h.below, h.apart, h.rare, h.nonneg,
    by simpa only [true_and] using h.hidden⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨e, a, b, c, d, by simpa only [true_and] using f⟩⟩,
  fun _ => by simp only [Family.Hidden, Family.Open, not_forall, exists_prop]; rfl, fun _ _ _ => rfl, fun _ => .rfl, fun _ => trivial,
  fun _ _ => ⟨fun | .pub h => .inl h | .shown h => .inr (.inl h) | .hash h k => .inr (.inr ⟨h, k⟩),
    fun h => h.elim .pub (·.elim .shown fun h => .hash h.1 h.2)⟩⟩
theorem families : Families := fun _ _ _ _ α _ _ _ F ε δ ok => have ⟨a, b, c, d, e⟩ := delay
  ⟨fun p E => ⟨fun j q k h n => ⟨a _ _ _ _ F ε δ ok α p j q k h E n, fun m δ' x y => b _ _ _ _ F ε δ ok m δ' x α p j q k h E y n⟩,
    c _ _ _ _ F ε δ ok α p E, e _ _ _ _ F ε δ ok α p⟩,
   fun g s => have d := d _ _ _ _ F ε δ ok g s; d.1.exists.imp fun v h => ⟨h, d.2 v h⟩⟩
theorem systems : Systems := fun X ι Y S _ _ _ _ _ Λ ε δ ok fit => have ⟨a, b, c⟩ := simulates; have b := b X ι Y S Λ ε δ ok fit
  ⟨b.1, fun A h n => by simpa using b.2 A 0 0 h ((a ..).1 A h n), fun A q d h n => ⟨b.2 _ q d h ((a ..).2 A q d h n),
    fun C δ' x => c X ι Y S Λ ε δ δ' C ok x fit _ q d h ((a ..).2 A q d h n)⟩⟩
theorem headlines : Premises ∧ Families ∧ Systems := ⟨premises, families, systems⟩
end Vrf.Hash.Delay.Witness
