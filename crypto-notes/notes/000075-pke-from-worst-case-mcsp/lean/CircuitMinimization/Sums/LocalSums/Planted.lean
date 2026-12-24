import CircuitMinimization.Sums.Garbling.Tools

/-! # Rules for planted instances -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums.IsPlanted
open Pke Finset
open Pke.Kdm (Str)
open CircuitMinimization.Sums.Garbling

variable {C : Cipher} {O O' X X' Ω P : Type} [Bits O] [Bits O'] [Fintype X] [Fintype X'] [Finite Ω] [Nonempty Ω] [Finite P]
  [Nonempty P] {n m : ℕ} {μ ν : Law (O × (X → F2 → C.Key))} {decode : O → (X → F2) → X → C.Key} {good : (X → F2) → Prop}
  {decode' : O' → (X' → F2) → X' → C.Key} {good' : (X' → F2) → Prop}

theorem weaken (h : IsPlanted C n μ decode good) (le : n ≤ m) : IsPlanted C m μ decode good :=
  let ⟨Ξ, o, x, ok, near⟩ := h
  ⟨Ξ, o, x, ok, near.mono le⟩

theorem of_near (h : IsPlanted C n ν decode good) (close : C.Near m μ ν) : IsPlanted C (m + n) μ decode good :=
  let ⟨Ξ, o, x, ok, near⟩ := h
  ⟨Ξ, o, x, ok, close.trans near⟩

theorem of_eq (h : IsPlanted C n ν decode good) (same : μ = ν) : IsPlanted C n μ decode good := same ▸ h

/-- A mixture of planted instances is planted. -/
theorem mixture {Z : P → Ω → O × (X → F2 → C.Key)} (h : ∀ ρ, IsPlanted C n (law (Z ρ)) decode good) :
    IsPlanted C n (law fun p : P × Ω => Z p.1 p.2) decode good := by
  classical
  choose Ξ o x ok near using h
  refine ⟨.of (P × ∀ ρ, Ξ ρ), fun ξ => o ξ.1 (ξ.2 ξ.1), fun ξ => x ξ.1 (ξ.2 ξ.1), fun ξ => ok _ _, ?_⟩
  have same (ρ : P) := law_comp_fst (Ξ := X → F2 → C.Key) (fun _ => law_apply (K := fun ρ => Ξ ρ) ρ)
    fun p => (o ρ p.1, plant₂ (decode (o ρ p.1) (x ρ p.1)) (x ρ p.1) p.2)
  exact near_of (near_mix fun ρ => near_of (near ρ) rfl (same ρ)) rfl
    (rearrange (fun p : (P × ∀ ρ, Ξ ρ) × _ => (p.1.1, p.1.2, p.2)) fun p => ((p.1, p.2.1), p.2.2))

/-- Let the labels Y be uniform. If the public string can be simulated from the selected labels, and determines them, then the instance
is planted. -/
theorem of_simulator {real : (X → F2 → C.Key) → Ω → O} (x : P → X → F2) (sim : P → (X → C.Key) → O) (ok : ∀ ρ, good (x ρ))
    (correct : ∀ ρ Λ, decode (sim ρ Λ) (x ρ) = Λ)
    (near : ∀ Y, C.Near n (law (real Y)) (law fun ρ => sim ρ fun a => Y a (x ρ a))) :
    IsPlanted C n (law fun p : (X → F2 → C.Key) × Ω => (real p.1 p.2, p.1)) decode good := by
  refine ⟨.of ((X → C.Key) × P), fun ξ => sim ξ.2 ξ.1, fun ξ => x ξ.2, fun ξ => ok _,
    near_of (near_mix fun Y => near_map (near Y) (fun o => (o, Y)) (by fun_prop)) rfl ?_⟩
  refine Eq.trans ?_ ((selected_first x fun ρ Λ Y => (sim ρ Λ, Y)).symm.trans (rearrange (fun p => (p.2, p.1)) fun p => (p.2, p.1)))
  exact rearrange (fun p : ((X → C.Key) × P) × _ => (p.1.1, p.1.2, p.2)) (fun p => ((p.1, p.2.1), p.2.2))
    fun p => congrArg (fun Λ => (_, plant₂ Λ _ _)) (correct _ _)

/-- The public string may be rewritten, bit by bit, if the decoder can undo it. -/
theorem rewrite {Z : Ω → O × (X → F2 → C.Key)} (h : IsPlanted C n (law Z) decode good) (f : O → O') (shift : IsShift f)
    {decode' : O' → (X → F2) → X → C.Key} (correct : ∀ o x, decode' (f o) x = decode o x) :
    IsPlanted C n (law fun ω => (f (Z ω).1, (Z ω).2)) decode' good := by
  obtain ⟨Ξ, o, x, ok, near⟩ := h
  refine ⟨Ξ, fun ξ => f (o ξ), x, ok, ?_⟩
  simp only [correct]
  exact near_map near (fun z => (f z.1, z.2)) ((shift.comp IsShift.id.fst).prodMk IsShift.id.snd)

/-- Independent instances, side by side. -/
theorem copies {I : Type} [Fintype I] {Z : I → Ω → O × (X → F2 → C.Key)} {good : I → (X → F2) → Prop}
    (h : ∀ i, IsPlanted C n (law (Z i)) decode (good i)) :
    IsPlanted C (Fintype.card I * n) (law fun ω : I → Ω => (fun i => (Z i (ω i)).1, fun a : I × X => (Z a.1 (ω a.1)).2 a.2))
      (fun o x a => decode (o a.1) (fun b => x (a.1, b)) a.2) fun x => ∀ i, good i fun b => x (i, b) := by
  choose Ξ o x ok near using h
  refine ⟨.of (∀ i, Ξ i), fun ξ i => o i (ξ i), fun ξ a => x a.1 (ξ a.1) a.2, fun ξ i => ok i (ξ i),
    near_of (near_map (Cipher.Near.pi near) (fun z => (fun i => (z i).1, fun a : I × X => (z a.1).2 a.2)) (by fun_prop)) rfl ?_⟩
  exact rearrange (fun (p : (∀ i, Ξ i) × (I × X → F2 → C.Key)) i => (p.1 i, fun a => p.2 (i, a)))
    fun q => (fun i => (q i).1, fun a => (q a.1).2 a.2)

/-- Further hidden bits x₀ with uniform labels. The public string may use the labels that x₀ selects. -/
theorem extend {X₀ : Type} [Fintype X₀] {Z : Ω → O × (X → F2 → C.Key)} (h : IsPlanted C n (law Z) decode good) (x₀ : X₀ → F2)
    (f : (X₀ → C.Key) → O → O') (shift : ∀ Λ, IsShift (f Λ)) {decode' : O' → (X₀ ⊕ X → F2) → X₀ ⊕ X → C.Key}
    {good' : (X₀ ⊕ X → F2) → Prop} (ok : ∀ x, good' (Sum.elim x₀ x))
    (correct : ∀ Λ o x, good x → decode' (f Λ o) (Sum.elim x₀ x) = Sum.elim Λ (decode o x)) :
    IsPlanted C n (law fun p : (X₀ → F2 → C.Key) × Ω => (f (fun a => p.1 a (x₀ a)) (Z p.2).1, Sum.elim p.1 (Z p.2).2))
      decode' good' := by
  obtain ⟨Ξ, o, x, inner, near⟩ := h
  refine ⟨.of ((X₀ → C.Key) × Ξ), fun ξ => f ξ.1 (o ξ.2), fun ξ => Sum.elim x₀ (x ξ.2), fun ξ => ok _,
    near_of (near.shift (fun (Y : X₀ → F2 → C.Key) z => (f (fun a => Y a (x₀ a)) z.1, Sum.elim Y z.2)) fun Y =>
      ((shift _).comp IsShift.id.fst).prodMk ((IsShift.const Y).sumElim IsShift.id.snd)) rfl ?_⟩
  refine Eq.trans (Eq.symm ?_) ((selected_first (fun _ => x₀) fun (p : Ξ × (X → F2 → C.Key)) Λ Y =>
    (f Λ (o p.1), Sum.elim Y (plant₂ (decode (o p.1) (x p.1)) (x p.1) p.2))).symm.trans
      (rearrange (fun p => (p.2, p.1)) fun p => (p.2, p.1)))
  refine rearrange (Ω' := ((X₀ → C.Key) × Ξ) × (X₀ ⊕ X → F2 → C.Key)) (fun p => ((p.1, p.2.1.1), Sum.elim p.2.2 p.2.1.2))
    (fun q => (q.1.1, (q.1.2, fun a => q.2 (.inr a)), fun a => q.2 (.inl a))) (fun p => Prod.ext rfl ?_) (fun _ => rfl)
    fun q => Prod.ext rfl (funext fun a => by cases a <;> rfl)
  exact (plant₂_sumElim ..).symm.trans (congrArg (plant₂ · _ _) (correct p.1 (o p.2.1.1) _ (inner p.2.1.1)).symm)

/-- **The labels of a planted instance can be used for a garbling.** So if a string made from the instance and the garbling is planted once the
garbling is simulated, then it is planted. -/
theorem garbled {ι : Type} [Fintype ι] {φ : (X → F2) → ι → F2} {A : Str} {cost : ℕ} {Z : Ω → O × (X → F2 → C.Key)}
    (h : IsPlanted C n (law Z) decode good) (G : Garbling C φ A cost) (c : P → ι → A)
    (Φ : P → O × G.Ct → O' × (X' → F2 → C.Key)) (shift : ∀ ρ, IsShift (Φ ρ))
    (rest : ∀ o x η, good x →
      IsPlanted C m (law fun ρ => Φ ρ (o, G.simulate η x (decode o x) (∑ i, when (φ x i) (c ρ i)))) decode' good') :
    IsPlanted C (n + cost + m) (law fun p : (P × G.Ω) × Ω => Φ p.1.1 ((Z p.2).1, G.garble p.1.2 ((Z p.2).2, c p.1.1)))
      decode' good' := by
  obtain ⟨Ξ, o, x, ok, near⟩ := h
  have first := near.shift (fun (ρ : P × G.Ω) z => Φ ρ.1 (z.1, G.garble ρ.2 (z.2, c ρ.1))) fun ρ =>
    (shift ρ.1).comp (IsShift.id.fst.prodMk ((G.garble_shift ρ.2).comp (IsShift.id.snd.prodMk (.const _))))
  have second := near_mix fun ξ : Ξ × P => near_map (G.secure (x ξ.1) (decode (o ξ.1) (x ξ.1)) (c ξ.2))
    (fun ct => Φ ξ.2 (o ξ.1, ct)) ((shift ξ.2).comp ((IsShift.const _).prodMk .id))
  refine (mixture fun ξ : Ξ × G.Ξ => rest (o ξ.1) (x ξ.1) ξ.2 (ok ξ.1)).of_near (first.trans (near_of second ?_ ?_))
  · exact rearrange (fun p => ((p.2.1, p.1.1), p.1.2, p.2.2)) fun p => ((p.1.2, p.2.1), p.1.1, p.2.2)
  · exact rearrange (fun p => ((p.1.1, p.2), p.1.2)) fun p => ((p.1.1, p.2), p.1.2)

end CircuitMinimization.Sums.IsPlanted
