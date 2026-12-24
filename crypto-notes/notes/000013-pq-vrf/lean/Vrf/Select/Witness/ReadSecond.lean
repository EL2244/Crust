import Vrf.Select.Main
import Vrf.Select.Witness.Chains
/-! # Pins: what the theorems of Main.lean give, read with no exceptional tables -/
noncomputable section
namespace Vrf.Select.Witness
open Classical Common Quantum Function Vrf.Qrom
attribute [-instance] Subtype.instDecidableEq

/-- Each theorem keeps all its parts. -/
theorem parts : (Tuples ∧ TuplesPlain ∧ TuplesAfter ∧ Sides) ∧
    (Digests ∧ DigestsAt ∧ DigestsShared ∧ DigestsClassical ∧ DigestsAfter True chainBound ∧ DigestsAfter False sharedBound) ∧
    (ExpandHash ∧ ExpandPoints ∧ ExpandCipher ∧ ExpandAt ∧ ExpandShare ∧ ExpandEach) ∧
    (GrindLaw ∧ GrindCounts ∧ GrindShare ∧ GrindAt ∧ PairShare ∧ GrindDigests ∧ GrindShared ∧ GrindPage) ∧ GrindAtAny ∧ GrindPageAny :=
  ⟨selection, chains, expansion, grinding, grindingAny⟩

/-- The chain lemma for each quantum player, with and without a verifier after it. Only chainBound assumes separate oracles. -/
def ChainsRead : Prop := ∀ (Z G K α β : Type) (V : Z → Type) (RG : G → Type) (J : ℕ) (D : Fin J → Type) (C : Chain V K D)
  [∀ z, Fintype (V z)] [∀ k, Fintype (C.Cell k)] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] ν (E : Env G RG) a o
  (p : Prog (Z ⊕ G) (Two V RG) α) (script : α → (Fin J → Z) × K) (q d h : ℕ) (ε M : ℝ), 0 ≤ ε → 0 < M →
  (∀ i, M ≤ Fintype.card (D i)) → C.Ok ν o ε → Tabled E a → Player a (o ∘ C.cell) q d h p → let W := Core.work q d (h + 1)
  (∀ test, Implies ν E p test (fun g y => C.Hit g (script y).1 (script y).2) →
    passes ν E p test ≤ .ofReal (sharedBound W ε M J) ∧ (C.Apart → passes ν E p test ≤ .ofReal (chainBound W ε M J))) ∧
  ∀ (verify : α → Prog (Z ⊕ G) (Two V RG) β) test, let r := p >>= fun y => (y, ·) <$> verify y
    Implies ν E r test (fun g y => C.Hit g (script y.1).1 (script y.1).2) →
    passes ν E r test ≤ .ofReal (sharedBound W ε M J) ∧ (C.Apart → passes ν E r test ≤ .ofReal (chainBound W ε M J))
theorem chainsRead : ChainsRead := fun Z G K α β V RG J D C _ _ _ _ ν E a o p script q d h ε M e m c ok t pl => by
  have z : mean (tables fun z : (∅ : Finset Z) => ν z) (fun _ => ind False) ≤ .ofReal 0 := by simp [ind]
  refine ⟨fun test i => ⟨?_, fun x => ?_⟩, fun verify test i => ⟨?_, fun x => ?_⟩⟩
  · exact (chains.2.2.1 q d h Z G K α V RG J D C ν E a o p test script ∅ (fun _ => False) ε M 0 e m le_rfl z c ok nofun t pl
      fun g f y s w => .inr (i g f y s w)).trans_eq (by rw [add_zero])
  · exact (chains.1 q d h Z G K α V RG J D C ν E a o p test script ∅ (fun _ => False) ε M 0 e m le_rfl z c ok (fun _ => x) t pl
      fun g f y s w => .inr (i g f y s w)).trans_eq (by rw [add_zero])
  · exact (chains.2.2.2.2.2 Z G K α β V RG J D C ν E a o p verify test script q d h ∅ (fun _ => False) ε M 0 e m le_rfl z c ok nofun t pl
      fun g f y s w => .inr (i g f y s w)).trans_eq (by rw [add_zero])
  · exact (chains.2.2.2.2.1 Z G K α β V RG J D C ν E a o p verify test script q d h ∅ (fun _ => False) ε M 0 e m le_rfl z c ok (fun _ => x) t pl
      fun g f y s w => .inr (i g f y s w)).trans_eq (by rw [add_zero])

/-- The chain of two digests, where each message may serve either digest. -/
def either {D C : Type} [Nonempty D] (f : (Fin 2 → Pt D) → C) : Chain (Pt.Ans D C) (Pt D) (J := 2) fun _ => D :=
  { two f with kind := fun z _ => z.isLeft }
instance {D C : Type} [Nonempty D] (f : (Fin 2 → Pt D) → C) (k) : Fintype ((either f).Cell k) := Fintype.subtypeEq k
/-- It meets the premises of sharedBound, and not those of chainBound. -/
theorem either_at (f : (Fin 2 → Pt (Fin (2 ^ 256))) → Fin (2 ^ 128)) :
    (either f).Ok (fun _ => unif _) all (1 / 2 ^ 128) ∧ ¬ (either f).Apart := by
  have o := (two_at f).1
  refine ⟨⟨fun z i k => ?_, o.later, o.used, o.last, o.rare⟩, fun h => absurd (h (.inl (.inl 0)) 0 1 rfl rfl) (by decide)⟩
  obtain ⟨x, rfl⟩ := Sum.isLeft_iff.1 k
  exact ⟨rfl, PMF.map_id _, fun _ e => e⟩

/-- The plain case of the selection lemma, and the case with a free verifier, keep the density. -/
def TuplesRead : Prop :=
  (∀ (X Y G : Type) (RG : G → Type) [Fintype Y] [Nonempty Y] (ν : (c : X ⊕ G) → PMF (Two (fun _ => Y) RG c)) (t : ℕ)
    (S : Set (Fin t → Y)) (A : Attacker Unit (X ⊕ G) (Two (fun _ => Y) RG) (Fin t → X)) (q d c : ℕ), (∀ x, ν (.inl x) = unif Y) →
    A.Meets Sum.isLeft (Reads all Sum.isLeft · 1) q d c → (Env.random ν).Pr (do
      let x ← A.shadow (); let y ← each t fun i => call (R := Two (fun _ => Y) RG) (.inl (x i)); pure (Injective x ∧ y ∈ S)) ≤
      Core.work q d (c + t) ^ t * Core.mass (unif _) S) ∧
  ∀ (Z G Y α β : Type) (V : Z → Type) (RG : G → Type) [∀ z, Fintype (V z)] ν (E : Env G RG) a o (t : ℕ) (P : Places V Y t) S
    (p : Prog (Z ⊕ G) (Two V RG) α) (verify : α → Prog (Z ⊕ G) (Two V RG) β) test (points : α → Fin t → Z) (q d h : ℕ),
    P.Ok ν o → Tabled E a → Player a o q d h p → let r := p >>= fun y => (y, ·) <$> verify y
    Implies ν E r test (fun g y => P.Hit S g (points y.1)) → passes ν E r test ≤ .ofReal (Core.work q d (h + 1) ^ t) * P.density S
theorem tuplesRead : TuplesRead := ⟨selection.2.1, selection.2.2.1⟩

/-- Chernoff's value, and the excess 2^-19 for a cipher in counter mode. -/
def ExpandRead : Prop := (∀ δ r n, tail δ r n = Real.exp (-(δ ^ 2 * r * n / (2 + δ)))) ∧
  ∀ (C D ι B : Type) [Fintype C] [Fintype D] [Fintype ι] [Fintype B] [Nonempty B] (ε : ℝ) (ctr : ι → B) (L : C → D → Set (ι → B)),
    Fintype.card D = 2 ^ 256 → 1 / 2 ^ 150 ≤ ε → Fintype.card ι ≤ 2 ^ 20 → Fintype.card B = 2 ^ 128 → Injective ctr → Thin L ε →
    Core.mass (unif (D → Equiv.Perm B)) {π' | Crowded L ((1 + 1 / 2 ^ 19) * ε) fun s i => π' s (ctr i)} ≤
      Fintype.card C * Real.exp (-2 ^ 64)
theorem expandRead : ExpandRead :=
  ⟨fun _ _ _ => rfl, fun C D ι B _ _ _ _ _ ε ctr L a b => (expansion.2.2.2.1 C D ε a b).2.2 ι B ctr L⟩

/-- The chain lemma with grinding, for each quantum player, where the chain meets its conditions for each cipher. In the form with two points
the share of the last call is (1 + 2^-20) 2^-g ε. -/
def GrindRead : Prop := ∀ (Z G H I R K α : Type) (V : Z → Type) (RG : G → Type) [AddCommGroup R] [Fintype H] [Fintype I] [Nonempty I]
  [Fintype R] [∀ c, Fintype (WithF V H I R c)] (J : ℕ) (D : Fin J → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  (C : (H → Equiv.Perm (I × R)) → Chain (WithF V H I R) K D) [∀ c k, Fintype ((C c).Cell k)] ν (E : Env G RG) a o (o' : K → Bool)
  (p : Prog _ (WithCipher V RG H I R) α) test (script : (H → Equiv.Perm (I × R)) → α → (Fin J → Z ⊕ H × I) × K) (q d h : ℕ) (ε : ℝ),
  0 ≤ ε → (∀ i, Fintype.card (D i) = 2 ^ 256) → Tabled E a →
  Counted (Sum.elim (Sum.elim all a) all) (Sum.elim (Sum.elim o fun _ => false) all) 1 q d h p →
  (∀ c, o' ∘ (C c).cell = Sum.elim o all) →
  (∀ c, Implies (lawF ν) E (p.via (route c)) test fun t y => (C c).Hit t (script c y).1 (script c y).2) →
  let x := (Core.beside (Core.beside (.random ν) E) (Core.idealCipher H (I × R))).Pr (test <$> p); let W := Core.work q d (h + 1)
  ((∀ c, (C c).Ok (lawF ν) o' ε) → x ≤ sharedBound W ε (2 ^ 256) J ∧ ((∀ c, (C c).Apart) → x ≤ chainBound W ε (2 ^ 256) J)) ∧
  ∀ (T : H → I → Set (I × R)) (at' : K → H × I) (Δ : K → Z)
    (rest : (H → Equiv.Perm (I × R)) → Table (WithF V H I R) → (Fin J → Z ⊕ H × I) → K → Prop) (g : ℕ),
    Fintype.card H = 2 ^ 256 → Fintype.card I = 2 ^ 32 → Fintype.card R = 2 ^ 96 → g ≤ 32 →
    (∀ h i, Core.mass (unif _) (T h i) ≤ 1 / 2 ^ g) → (∀ c, (C c).Ok (lawF ν) o' 1 ∧ (C c).Apart) →
    (∀ c t m k, (C c).lucky t m k → (C c).cell (.inr (at' k)) = k ∧ (C c).cell (.inl (Δ k)) = k ∧
      shifted c (fun u => t (.inr u)) (at' k).1 ((at' k).2, 0) ∈ T (at' k).1 (at' k).2 ∧ rest c t m k) →
    (∀ c t m k, mean (ν (Δ k)) (fun v => ind (rest c (update t (.inl (Δ k)) v) m k)) ≤ .ofReal ε) →
    x ≤ chainBound W ((1 + 1 / 2 ^ 20) * (1 / 2 ^ g) * ε) (2 ^ 256) J + Real.exp (-2 ^ 22)
theorem grindRead : GrindRead := fun Z G H I R K α V RG _ _ _ _ _ _ J D _ _ C _ ν E a o o' p test script q d h ε e c t n s i => by
  have m (j) : (2 : ℝ) ^ 256 ≤ Fintype.card (D j) := by rw [c]; norm_num
  have z : mean (tables fun z : (∅ : Finset (Z ⊕ H × I)) => lawF (R := R) ν z.1) (fun _ => ind False) ≤ .ofReal 0 := by simp [ind]
  have b : Core.mass (unif (H → Equiv.Perm (I × R))) ∅ ≤ 0 := by simp [Core.mass]
  refine ⟨fun ok => ⟨?_, fun x => ?_⟩, fun T at' Δ rest g a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ =>
    grinding.2.2.2.2.2.2.2 Z G H I R K α V RG J D C ν E a o o' p test script T at' Δ rest q d h g ε e a₁ a₂ a₃ a₄ a₅ c t n
      fun w => ⟨s w, (a₆ w).1, (a₆ w).2, a₇ w, a₈ w, i w⟩⟩
  · exact (grinding.2.2.2.2.2.2.1 Z G H I R K α V RG J D C ν E a o o' p test script ∅ ∅ (fun _ _ => False) q d h ε (2 ^ 256) 0 0 e
      (by positivity) le_rfl m t b n fun w _ => ⟨s w, ok w, nofun, z, fun g f y u v => .inr (i w g f y u v)⟩).trans_eq (by simp)
  · exact (grinding.2.2.2.2.2.1 Z G H I R K α V RG J D C ν E a o o' p test script ∅ ∅ (fun _ _ => False) q d h ε (2 ^ 256) 0 0 e
      (by positivity) le_rfl m t b n fun w _ => ⟨s w, ok w, fun _ => x w, z, fun g f y u v => .inr (i w g f y u v)⟩).trans_eq (by simp)
end Vrf.Select.Witness
