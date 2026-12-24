import Vrf.Select.Statement.Expand
/-! # Grinding by a cipher (designs/d-symmetric/proofs.md, section 2)

The cipher has keys in H and blocks (i, r), with the counter i in I and the rest r in the group R. It is written as
E_h(i, r) = π_h(i, r + F(h, i)), for an ideal cipher π and a random oracle F, and π is given to the player. -/
noncomputable section
namespace Vrf.Select
open Classical Common Quantum Function Vrf.Qrom
variable {Z G H I R α : Type} {V : Z → Type} {RG : G → Type} [AddCommGroup R]

/-- Random oracles and the side world, and then the cipher in both directions. -/
abbrev WithCipher (V : Z → Type) (RG : G → Type) (H I R : Type) : (Z ⊕ G) ⊕ H × Bool × I × R → Type :=
  Two (Two V RG) fun _ => I × R
/-- The answers of the random oracles and of F. -/
abbrev WithF (V : Z → Type) (H I R : Type) : Z ⊕ H × I → Type := Two V fun _ => R
/-- The cipher that π and F make. -/
def shifted (π : H → Equiv.Perm (I × R)) (F : H × I → R) (h : H) : Equiv.Perm (I × R) :=
  (Equiv.prodCongrRight fun i => Equiv.addRight (F (h, i))).trans (π h)
/-- A call of the cipher, in either direction, makes one call of F. -/
def route (π : H → Equiv.Perm (I × R)) :
    (c : (Z ⊕ G) ⊕ H × Bool × I × R) → Prog ((Z ⊕ H × I) ⊕ G) (Two (WithF V H I R) RG) (WithCipher V RG H I R c)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret
  | .inl (.inr x) => .ask (.inr x) .ret
  | .inr (h, true, i, r) => .ask (.inl (.inr (h, i))) fun f => .ret (π h (i, r + f))
  | .inr (h, false, y) => let u := (π h).symm y; .ask (.inl (.inr (h, u.1))) fun f => .ret (u.1, u.2 - f)
/-- F is uniform. -/
def lawF [Fintype R] (ν : (z : Z) → PMF (V z)) : (c : Z ⊕ H × I) → PMF (WithF V H I R c) | .inl z => ν z | .inr _ => unif R
/-- For some key and counter, more than the share r of the values of F makes the counter valid. -/
def Dense [Fintype R] (T : H → I → Set (I × R)) (r : ℝ) (π : H → Equiv.Perm (I × R)) : Prop :=
  ∃ h i, r * Fintype.card R < (Finset.univ.filter fun f => π h (i, f) ∈ T h i).card

/-- **E is ideal.** The routine answers by the shifted cipher, and the game with an ideal cipher is the mean over π of the
game with F. -/
def GrindLaw : Prop := ∀ (Z G H I R α : Type) (V : Z → Type) (RG : G → Type) [AddCommGroup R] [Fintype H] [Fintype I] [Fintype R],
  (∀ π (g : Table (Two (WithF V H I R) RG)) c, fixed g (route π (.inr c)) =
    .pure (Core.both (shifted π (fun u => g (.inl (.inr u))) c.1) c.2)) ∧
  ∀ ν (E : Env G RG) (p : Prog _ (WithCipher V RG H I R) α),
    (Core.beside (Core.beside (.random ν) E) (Core.idealCipher H (I × R))).law p =
      (unif (H → Equiv.Perm (I × R))).bind fun π => (Core.beside (.random (lawF ν)) E).law (p.via (route π))
/-- **A query depends on one point of F.** If the calls of the cipher count, the counts stay. -/
def GrindCounts : Prop := ∀ (Z G H I R α : Type) (V : Z → Type) (RG : G → Type) [AddCommGroup R] a o (q d h : ℕ) π
  (p : Prog _ (WithCipher V RG H I R) α), Counted (Sum.elim (Sum.elim all a) all) (Sum.elim (Sum.elim o fun _ => false) all) 1 q d h p →
  Player a (Sum.elim o all) q d h (p.via (route π))
/-- **Valid counters.** Each set T h i has density ρ at most. -/
def GrindShare : Prop := ∀ (H I R : Type) [AddCommGroup R] [Fintype H] [Fintype I] [Nonempty I] [Fintype R]
  (T : H → I → Set (I × R)) (ρ δ : ℝ), 0 ≤ δ → 0 ≤ ρ → (∀ h i, Core.mass (unif _) (T h i) ≤ ρ) →
  Core.mass (unif _) {π | Dense T ((1 + δ) * ρ) π} ≤ Fintype.card H * Fintype.card I * tail δ ρ (Fintype.card R) ∧
  ∀ r π F, ¬ Dense T r π → ∀ h i,
    mean (unif R) (fun f => ind (shifted π (update F (h, i) f) h (i, 0) ∈ T h i)) ≤ .ofReal r
/-- In numbers: keys of 256 bits, counters of 32 bits, 96 further bits and g ≤ 32. -/
def GrindAt : Prop := ∀ (H I R : Type) [AddCommGroup R] [Fintype H] [Fintype I] [Nonempty I] [Fintype R]
  (T : H → I → Set (I × R)) (g : ℕ), Fintype.card H = 2 ^ 256 → Fintype.card I = 2 ^ 32 → Fintype.card R = 2 ^ 96 → g ≤ 32 →
  (∀ h i, Core.mass (unif _) (T h i) ≤ 1 / 2 ^ g) →
  Core.mass (unif _) {π | Dense T ((1 + 1 / 2 ^ 20) * (1 / 2 ^ g)) π} ≤ Real.exp (-2 ^ 22)
/-- **Two points as one last call.** In a cell that holds u and w, such as F(h, i) and the hash for Δ, the shares multiply. -/
def PairShare : Prop := ∀ (X : Type) (V : X → Type) [Fintype X] [∀ x, Fintype (V x)] (ν : (x : X) → PMF (V x)) (u w : X)
  (A : Set (V u)) (B : V u → Set (V w)) (r ε : ℝ), u ≠ w → 0 ≤ r → mean (ν u) (fun v => ind (v ∈ A)) ≤ .ofReal r →
  (∀ f, mean (ν w) (fun v => ind (v ∈ B f)) ≤ .ofReal ε) →
  mean (tables ν) (fun g => ind (g u ∈ A ∧ g w ∈ B (g u))) ≤ .ofReal (r * ε)
/-- The chain lies on the random oracles and F, and may follow π. It meets its
conditions for each π outside a set of chance β. Tables that are bad on F are excepted at their chance β'. -/
def GrindChains (apart : Prop) (bound : (W ε M : ℝ) → ℕ → ℝ) : Prop := ∀ (Z G H I R K α : Type) (V : Z → Type) (RG : G → Type)
  [AddCommGroup R] [Fintype H] [Fintype I]
  [Fintype R] [∀ c, Fintype (WithF V H I R c)] (J : ℕ) (D : Fin J → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  (C : (H → Equiv.Perm (I × R)) → Chain (WithF V H I R) K D) [∀ π k, Fintype ((C π).Cell k)] ν (E : Env G RG) a o (o' : K → Bool)
  (p : Prog _ (WithCipher V RG H I R) α) test (script : (H → Equiv.Perm (I × R)) → α → (Fin J → Z ⊕ H × I) × K) Bad
  (F : Finset (Z ⊕ H × I)) (bad : (H → Equiv.Perm (I × R)) → ((z : F) → WithF V H I R z) → Prop)
  (q d h : ℕ) (ε M β β' : ℝ), 0 ≤ ε → 0 < M → 0 ≤ β' → (∀ i, M ≤ Fintype.card (D i)) → Tabled E a → Core.mass (unif _) Bad ≤ β →
  Counted (Sum.elim (Sum.elim all a) all) (Sum.elim (Sum.elim o fun _ => false) all) 1 q d h p →
  (∀ π ∉ Bad, o' ∘ (C π).cell = Sum.elim o all ∧ (C π).Ok (lawF ν) o' ε ∧ (apart → (C π).Apart) ∧
    mean (tables fun z : F => lawF (R := R) ν z.1) (fun w => ind (bad π w)) ≤ .ofReal β' ∧
    Implies (lawF ν) E (p.via (route π)) test fun g y => bad π (fun z => g z) ∨ (C π).Hit g (script π y).1 (script π y).2) →
  (Core.beside (Core.beside (.random ν) E) (Core.idealCipher H (I × R))).Pr (test <$> p) ≤
    bound (Core.work q d (h + 1)) ε M J + β' + β
/-- **The chain lemma with grinding by a cipher**, and the same for digests that may share an oracle. -/
def GrindDigests : Prop := GrindChains True chainBound
def GrindShared : Prop := GrindChains False sharedBound
/-- **The form with two points.** The cell of a last call k holds F(h, i) and the point Δ k. A lucky answer needs a valid counter
and an event of share ε at Δ k, whatever the other points hold. Ok at the share 1 gives the shape of the chain alone. -/
def GrindPage : Prop := ∀ (Z G H I R K α : Type) (V : Z → Type) (RG : G → Type) [AddCommGroup R] [Fintype H] [Fintype I] [Nonempty I]
  [Fintype R] [∀ c, Fintype (WithF V H I R c)] (J : ℕ) (D : Fin J → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  (C : (H → Equiv.Perm (I × R)) → Chain (WithF V H I R) K D) [∀ π k, Fintype ((C π).Cell k)] ν (E : Env G RG) a o (o' : K → Bool)
  (p : Prog _ (WithCipher V RG H I R) α) test (script : (H → Equiv.Perm (I × R)) → α → (Fin J → Z ⊕ H × I) × K)
  (T : H → I → Set (I × R)) (at' : K → H × I) (Δ : K → Z)
  (rest : (H → Equiv.Perm (I × R)) → Table (WithF V H I R) → (Fin J → Z ⊕ H × I) → K → Prop)
  (q d h g : ℕ) (ε : ℝ), 0 ≤ ε → Fintype.card H = 2 ^ 256 → Fintype.card I = 2 ^ 32 → Fintype.card R = 2 ^ 96 → g ≤ 32 →
  (∀ h i, Core.mass (unif _) (T h i) ≤ 1 / 2 ^ g) → (∀ i, Fintype.card (D i) = 2 ^ 256) → Tabled E a →
  Counted (Sum.elim (Sum.elim all a) all) (Sum.elim (Sum.elim o fun _ => false) all) 1 q d h p →
  (∀ π, o' ∘ (C π).cell = Sum.elim o all ∧ (C π).Ok (lawF ν) o' 1 ∧ (C π).Apart ∧
    (∀ t m k, (C π).lucky t m k → (C π).cell (.inr (at' k)) = k ∧ (C π).cell (.inl (Δ k)) = k ∧
      shifted π (fun u => t (.inr u)) (at' k).1 ((at' k).2, 0) ∈ T (at' k).1 (at' k).2 ∧ rest π t m k) ∧
    (∀ t m k, mean (ν (Δ k)) (fun v => ind (rest π (update t (.inl (Δ k)) v) m k)) ≤ .ofReal ε) ∧
    Implies (lawF ν) E (p.via (route π)) test fun t y => (C π).Hit t (script π y).1 (script π y).2) →
  (Core.beside (Core.beside (.random ν) E) (Core.idealCipher H (I × R))).Pr (test <$> p) ≤
    chainBound (Core.work q d (h + 1)) ((1 + 1 / 2 ^ 20) * (1 / 2 ^ g) * ε) (2 ^ 256) J + Real.exp (-2 ^ 22)
/-- Both hold for any density ρ ≥ 2^-32, such as the threshold 2^(b - 64)/d on 64 bits. -/
def GrindAtAny : Prop := ∀ (H I R : Type) [AddCommGroup R] [Fintype H] [Fintype I] [Nonempty I] [Fintype R]
  (T : H → I → Set (I × R)) (ρ : ℝ), Fintype.card H = 2 ^ 256 → Fintype.card I = 2 ^ 32 → Fintype.card R = 2 ^ 96 → 1 / 2 ^ 32 ≤ ρ →
  (∀ h i, Core.mass (unif _) (T h i) ≤ ρ) → Core.mass (unif _) {π | Dense T ((1 + 1 / 2 ^ 20) * ρ) π} ≤ Real.exp (-2 ^ 22)
def GrindPageAny : Prop := ∀ (Z G H I R K α : Type) (V : Z → Type) (RG : G → Type) [AddCommGroup R] [Fintype H] [Fintype I] [Nonempty I]
  [Fintype R] [∀ c, Fintype (WithF V H I R c)] (J : ℕ) (D : Fin J → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  (C : (H → Equiv.Perm (I × R)) → Chain (WithF V H I R) K D) [∀ π k, Fintype ((C π).Cell k)] ν (E : Env G RG) a o (o' : K → Bool)
  (p : Prog _ (WithCipher V RG H I R) α) test (script : (H → Equiv.Perm (I × R)) → α → (Fin J → Z ⊕ H × I) × K)
  (T : H → I → Set (I × R)) (at' : K → H × I) (Δ : K → Z)
  (rest : (H → Equiv.Perm (I × R)) → Table (WithF V H I R) → (Fin J → Z ⊕ H × I) → K → Prop)
  (q d h : ℕ) (ρ ε : ℝ), 0 ≤ ε → Fintype.card H = 2 ^ 256 → Fintype.card I = 2 ^ 32 → Fintype.card R = 2 ^ 96 → 1 / 2 ^ 32 ≤ ρ →
  (∀ h i, Core.mass (unif _) (T h i) ≤ ρ) → (∀ i, Fintype.card (D i) = 2 ^ 256) → Tabled E a →
  Counted (Sum.elim (Sum.elim all a) all) (Sum.elim (Sum.elim o fun _ => false) all) 1 q d h p →
  (∀ π, o' ∘ (C π).cell = Sum.elim o all ∧ (C π).Ok (lawF ν) o' 1 ∧ (C π).Apart ∧
    (∀ t m k, (C π).lucky t m k → (C π).cell (.inr (at' k)) = k ∧ (C π).cell (.inl (Δ k)) = k ∧
      shifted π (fun u => t (.inr u)) (at' k).1 ((at' k).2, 0) ∈ T (at' k).1 (at' k).2 ∧ rest π t m k) ∧
    (∀ t m k, mean (ν (Δ k)) (fun v => ind (rest π (update t (.inl (Δ k)) v) m k)) ≤ .ofReal ε) ∧
    Implies (lawF ν) E (p.via (route π)) test fun t y => (C π).Hit t (script π y).1 (script π y).2) →
  (Core.beside (Core.beside (.random ν) E) (Core.idealCipher H (I × R))).Pr (test <$> p) ≤
    chainBound (Core.work q d (h + 1)) ((1 + 1 / 2 ^ 20) * ρ * ε) (2 ^ 256) J + Real.exp (-2 ^ 22)
end Vrf.Select
