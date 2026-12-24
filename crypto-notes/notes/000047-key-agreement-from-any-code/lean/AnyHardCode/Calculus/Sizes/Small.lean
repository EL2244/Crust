import AnyHardCode.Calculus.Gates
import AnyHardCode.Calculus.Sizes.Soft

/-! # Short derivations of bounded size

A derivation is small if it has polylogarithmic length and each of its rounds sends `Õ(2^k)` bits. Sizes add inside a gate, and
putting two derivations end to end costs nothing. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {α β F : Type} [Field F] [Fintype F] [Coded F] {Λ j k K : α → ℕ} {A B C : α → Line F}

/-- A writing for the line has `Õ(2^k)` bits. -/
structure Line.Small (Λ : α → ℕ) (A : α → Line F) (k : α → ℕ) : Prop where
  soft : Soft Λ (fun a => width (A a).Data) k

/-- The derivation has `Õ(1)` rounds of `Õ(2^k)` bits. -/
structure Derivation.Small (Λ : α → ℕ) (d : ∀ a, A a ⊢ B a) (k : α → ℕ) : Prop where
  source : Line.Small Λ A k
  length : Soft (fun a => Λ a + k a) (fun a => (d a).length) fun _ => 0
  size : ∃ b, Soft Λ b k ∧ ∀ a i, ((d a).round i).size ≤ b a

namespace Line.Small

theorem pull (h : Line.Small Λ A k) (φ : β → α) (K : β → ℕ) (le : ∀ b, k (φ b) ≤ K b) :
    Line.Small (fun b => Λ (φ b)) (fun b => A (φ b)) K := ⟨h.soft.pull φ K le⟩

theorem congr (h : Line.Small Λ A k) (same : ∀ a, A a = B a) : Line.Small Λ B k := (funext same : A = B) ▸ h

@[size] theorem cond {b : α → Bool} (hA : Line.Small Λ A k) (hB : Line.Small Λ B k) :
    Line.Small Λ (fun a => cond (b a) (A a) (B a)) k :=
  ⟨(hA.soft.add hB.soft).of_le fun a => by cases b a; exacts [Nat.le_add_left .., Nat.le_add_right ..]⟩

@[size] theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hA : Line.Small Λ A k) (hB : Line.Small Λ B k) :
    Line.Small Λ (fun a => if c a then A a else B a) k := (cond (b := fun a => c a) hA hB).congr (by simp)

@[size] theorem sumElim {ι κ : α → Type} {A : ∀ a, ι a → Line F} {B : ∀ a, κ a → Line F} {s : ∀ a, ι a ⊕ κ a}
    (hA : Line.Small (fun p : Σ a, ι a => Λ p.1) (fun p => A p.1 p.2) fun p => k p.1)
    (hB : Line.Small (fun p : Σ a, κ a => Λ p.1) (fun p => B p.1 p.2) fun p => k p.1) :
    Line.Small Λ (fun a => Sum.elim (A a) (B a) (s a)) k := by
  obtain ⟨b, hb, le⟩ := hA.soft.exists_bound
  obtain ⟨b', hb', le'⟩ := hB.soft.exists_bound
  refine ⟨(hb.add hb').of_le fun a => ?_⟩
  rcases s a with i | i
  exacts [le_add_right (le ⟨a, i⟩), le_add_left (le' ⟨a, i⟩)]

theorem const (A : Line F) : Line.Small Λ (fun _ => A) fun _ => 0 := ⟨.const _⟩

end Line.Small

namespace Derivation.Small
variable {d : ∀ a, A a ⊢ B a} {d' : ∀ a, B a ⊢ C a}

theorem pull (h : Small Λ d k) (φ : β → α) (K : β → ℕ) (le : ∀ b, k (φ b) ≤ K b) :
    Small (fun b => Λ (φ b)) (fun b => d (φ b)) K :=
  ⟨h.source.pull φ K le, (h.length.use φ).weaken 0 (fun b => by have := le b; omega) fun _ => le_rfl,
    h.size.elim fun _ h => ⟨_, h.1.pull φ K le, fun b => h.2 (φ b)⟩⟩

theorem target (h : Small Λ d k) : Line.Small Λ B k :=
  h.size.elim fun _ h => ⟨h.1.of_le fun a =>
    (Nat.le_add_right _ _).trans (((d a).done _ le_rfl) ▸ h.2 a (d a).length : (Round.id (B a)).size ≤ _)⟩

@[size] theorem ofEq {same : ∀ a, A a = B a} (h : Line.Small Λ B k) : Small Λ (fun a => Derivation.ofEq (same a)) k :=
  ⟨h.congr fun a => (same a).symm, .const 0, _, h.soft.add h.soft, fun _ _ => le_rfl⟩

@[size] theorem cast {A' B' : α → Line F} {source : ∀ a, A a = A' a} {target : ∀ a, B a = B' a} (h : Small Λ d k) :
    Small Λ (fun a => (d a).cast (source a) (target a)) k := ⟨h.source.congr source, h.length, h.size⟩

theorem ofRound {R : α → Round F} {source : ∀ a, (R a).premise = A a} {target : ∀ a, (R a).conclusion = B a}
    (hR : Soft Λ (fun a => (R a).size) k) (hA : Line.Small Λ A k) (hB : Line.Small Λ B k) :
    Small Λ (fun a => .ofRound (R a) (source a) (target a)) k :=
  ⟨hA, .const 1, _, hR.add (hB.soft.add hB.soft), fun a i => by
    cases i
    exacts [Nat.le_add_right .., (congrArg (fun A => (Round.id A).size) (target a)).trans_le (Nat.le_add_left ..)]⟩

@[size] theorem convert {f : ∀ a, (A a).Data → Law (B a).Data}
    {holds : ∀ a v d, (A a).Holds v d → ∀ d' ∈ (f a d).support, (B a).Holds v d'} (hA : Line.Small Λ A k)
    (hB : Line.Small Λ B k) : Small Λ (fun a => Derivation.convert (A a) (B a) (f a) (holds a)) k :=
  ofRound (hA.soft.add hA.soft) hA hB

@[size] theorem trans (h : Small Λ d k) (h' : Small Λ d' k) : Small Λ (fun a => d a ≫ d' a) k := by
  obtain ⟨b, hb, le⟩ := h.size
  obtain ⟨b', hb', le'⟩ := h'.size
  refine ⟨h.source, h.length.add h'.length, _, hb.add hb', fun a i => ?_⟩
  dsimp only [Derivation.trans]
  split_ifs
  exacts [le_add_right (le ..), le_add_left (le' ..)]

/-- The bounds for a family hold for all values of a variable that they do not mention. -/
theorem exists_bounds {φ : β → α} {A B : β → Line F} {d : ∀ b, A b ⊢ B b}
    (h : Small (fun b => Λ (φ b)) d fun b => k (φ b)) :
    ∃ l s, Soft (fun a => Λ a + k a) l (fun _ => 0) ∧ Soft Λ s k ∧
      ∀ b, width (A b).Data ≤ s (φ b) ∧ (d b).length ≤ l (φ b) ∧ ∀ i, ((d b).round i).size ≤ s (φ b) := by
  obtain ⟨l, hl, short⟩ := Soft.exists_bound (Λ := fun a => Λ a + k a) (k := fun _ => 0) (φ := φ) h.length
  obtain ⟨b, hb, le⟩ := h.size
  obtain ⟨s, hs, small⟩ := (h.source.soft.add hb).exists_bound
  exact ⟨l, s, hl, hs, fun b =>
    ⟨le_of_add_le_left (small b), short b, fun i => (le b i).trans (le_of_add_le_right (small b))⟩⟩

/-- A derivation that is always one of two small ones. -/
theorem of_cover {γ : Type} {φ : β → α} {ψ : γ → α} {A₁ B₁ : β → Line F} {A₂ B₂ : γ → Line F} {d₁ : ∀ b, A₁ b ⊢ B₁ b}
    {d₂ : ∀ b, A₂ b ⊢ B₂ b} (h₁ : Small (fun b => Λ (φ b)) d₁ fun b => k (φ b))
    (h₂ : Small (fun b => Λ (ψ b)) d₂ fun b => k (ψ b))
    (cover : ∀ a, (∃ b, φ b = a ∧ A a = A₁ b ∧ (d a).length = (d₁ b).length ∧ (d a).round = (d₁ b).round) ∨
      ∃ b, ψ b = a ∧ A a = A₂ b ∧ (d a).length = (d₂ b).length ∧ (d a).round = (d₂ b).round) : Small Λ d k := by
  obtain ⟨l, s, hl, hs, le⟩ := h₁.exists_bounds
  obtain ⟨l', s', hl', hs', le'⟩ := h₂.exists_bounds
  refine ⟨⟨(hs.add hs').of_le fun a => ?_⟩, (hl.add hl').of_le fun a => ?_, _, hs.add hs', fun a i => ?_⟩ <;>
    rcases cover a with ⟨b, rfl, source, length, round⟩ | ⟨b, rfl, source, length, round⟩
  exacts [source ▸ le_add_right (le b).1, source ▸ le_add_left (le' b).1, length ▸ le_add_right (le b).2.1,
    length ▸ le_add_left (le' b).2.1, round ▸ le_add_right ((le b).2.2 i), round ▸ le_add_left ((le' b).2.2 i)]

@[size] theorem dite {c : α → Prop} [∀ a, Decidable (c a)] {d : ∀ a, c a → (A a ⊢ B a)} {d' : ∀ a, ¬c a → (A a ⊢ B a)}
    (yes : Small (fun p : {a // c a} => Λ p.1) (fun p => d p.1 p.2) fun p => k p.1)
    (no : Small (fun p : {a // ¬c a} => Λ p.1) (fun p => d' p.1 p.2) fun p => k p.1) :
    Small Λ (fun a => if h : c a then d a h else d' a h) k :=
  of_cover yes no fun a => if h : c a then .inl ⟨⟨a, h⟩, by simp [h]⟩ else .inr ⟨⟨a, h⟩, by simp [h]⟩

@[size] theorem onSum {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] {A B : ∀ a, ι a ⊕ κ a → Line F}
    {d : ∀ a i, A a (.inl i) ⊢ B a (.inl i)} {d' : ∀ a i, A a (.inr i) ⊢ B a (.inr i)} {s : ∀ a, ι a ⊕ κ a}
    (h : Small (fun p : Σ a, ι a => Λ p.1) (fun p => d p.1 p.2) fun p => k p.1)
    (h' : Small (fun p : Σ a, κ a => Λ p.1) (fun p => d' p.1 p.2) fun p => k p.1) :
    Small Λ (fun a => Derivation.onSum (A := A a) (B := B a) (d a) (d' a) (s a)) k :=
  of_cover h h' fun a => by
    rcases s a with i | i
    exacts [.inl ⟨⟨a, i⟩, rfl, rfl, rfl, rfl⟩, .inr ⟨⟨a, i⟩, rfl, rfl, rfl, rfl⟩]

variable {L : α → ℕ → Line F} {m : α → ℕ} {step : ∀ a (i : Fin (m a)), L a i ⊢ L a (i + 1)}

theorem iterate' (few : Soft (fun a => Λ a + k a) m fun _ => 0) (first : Line.Small Λ (fun a => L a 0) k)
    (h : Small (fun p : Σ a, Fin (m a) => Λ p.1) (fun p => step p.1 p.2) fun p => k p.1)
    (last : Line.Small Λ (fun a => L a (m a)) k) : Small Λ (fun a => Derivation.iterate (L a) (m a) (step a)) k := by
  obtain ⟨l, s, hl, hs, le⟩ := h.exists_bounds
  refine ⟨first, (few.mul (hl.add (.const 1))).of_le fun a =>
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (Finset.sup_le fun i _ => (le ⟨a, i⟩).2.1)), _,
    hs.add (last.soft.add last.soft), fun a i => ?_⟩
  dsimp only [Derivation.iterate, inTurn]
  split_ifs
  exacts [le_add_right ((le ⟨a, _⟩).2.2 _), Nat.le_add_left ..]

/-- A few small derivations, one after another. -/
@[size] theorem iterate (few : Soft Λ m fun _ => 0) (first : Line.Small Λ (fun a => L a 0) k)
    (h : Small (fun p : Σ a, Fin (m a) => Λ p.1) (fun p => step p.1 p.2) fun p => k p.1)
    (last : Line.Small Λ (fun a => L a (m a)) k) : Small Λ (fun a => Derivation.iterate (L a) (m a) (step a)) k :=
  iterate' (few.weaken 0 (fun _ => by omega) fun _ => le_rfl) first h last

end Derivation.Small

/-! ## Gates -/

theorem width_gate {ι : Type} [Fintype ι] [Coded ι] (Ξ : Gate F ι) (A : ι → Line F) :
    width (gate Ξ A).Data ≤ ∑ i, (width (A i).Data + 1) + (width F + 2) :=
  (width_prod F _).trans (by have := width_tuple fun i => (A i).Data; omega)

theorem Round.size_inGate {ι : Type} [Fintype ι] [Coded ι] (Ξ : Gate F ι) (R : ι → Round F) :
    (Round.inGate Ξ R).size ≤ ∑ i, ((R i).size + 2) + (2 * width F + 4) := by
  have := width_tuple fun i => (R i).Request
  have := width_tuple fun i => (R i).Reply
  refine (add_le_add (width_prod F _) (width_prod F _)).trans ?_
  simp only [Round.size, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at *
  omega

variable {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)] {Ξ : ∀ a, Gate F (ι a)} {A B : ∀ a, ι a → Line F}
  {d : ∀ a i, A a i ⊢ B a i} {share : (Σ a, ι a) → ℕ}

/-- The budget `K` is divided among the inputs. -/
structure Divides (Λ : α → ℕ) (share : (Σ a, ι a) → ℕ) (K : α → ℕ) : Prop where
  le : ∀ p, share p ≤ K p.1
  sum : Soft Λ (fun a => ∑ i, 2 ^ share ⟨a, i⟩) K

omit [∀ a, Coded (ι a)] in
theorem Count.divides (h : Count Λ ι j) : Divides Λ (fun p : Σ a, ι a => k p.1) fun a => j a + k a :=
  ⟨fun _ => Nat.le_add_left .., (h.card.mul (.two_pow (k := k))).of_le (by simp)⟩

omit [∀ a, Coded (ι a)] in
theorem Divides.soft_sum {f : (Σ a, ι a) → ℕ} (h : Divides Λ share K) (hf : Soft (fun p => Λ p.1) f share) :
    Soft Λ (fun a => ∑ i, f ⟨a, i⟩) K := by
  obtain ⟨c, hf⟩ := hf
  obtain ⟨c', sum⟩ := h.sum
  refine ⟨c + c', fun a => ?_⟩
  grw [pow_add, mul_assoc, ← sum a, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (hf ⟨a, i⟩).trans (by gcongr; exact h.le ⟨a, i⟩)

theorem Line.Small.gate' (h : Divides Λ share K) (hA : Line.Small (fun p : Σ a, ι a => Λ p.1) (fun p => A p.1 p.2) share) :
    Line.Small Λ (fun a => gate (Ξ a) (A a)) K :=
  ⟨((h.soft_sum (hA.soft.add (.const' 1))).add (.const' _)).of_le fun _ => width_gate ..⟩

theorem Derivation.Small.inGate' (h : Divides Λ share K) (hd : Small (fun p : Σ a, ι a => Λ p.1) (fun p => d p.1 p.2) share) :
    Small Λ (fun a => inGate (Ξ a) (d a)) K := by
  obtain ⟨l, _, hl, -, short⟩ := exists_bounds (φ := Sigma.fst) (Λ := Λ) (k := K) (hd.pull (fun p => p) _ h.le)
  obtain ⟨b, hb, le⟩ := hd.size
  have last := (Line.Small.gate' (Ξ := Ξ) h hd.target).soft
  refine ⟨.gate' h hd.source,
    (hl.add (.const 1)).of_le fun a => Nat.succ_le_succ (Finset.sup_le fun i _ => (short ⟨a, i⟩).2.1), _,
    ((h.soft_sum (hb.add (.const' 2))).add (.const' (2 * width F + 4))).add (last.add last), fun a i => ?_⟩
  dsimp only [AnyHardCode.inGate]
  split_ifs
  · exact le_add_right ((Round.size_inGate ..).trans (by gcongr with x; exact le ⟨a, x⟩ i))
  · exact Nat.le_add_left ..

@[size] theorem Line.Small.gate (count : Count Λ ι j)
    (h : Line.Small (fun p : Σ a, ι a => Λ p.1) (fun p => A p.1 p.2) fun p => k p.1) :
    Line.Small Λ (fun a => AnyHardCode.gate (Ξ a) (A a)) fun a => j a + k a := .gate' count.divides h

@[size] theorem Derivation.Small.inGate (count : Count Λ ι j)
    (h : Small (fun p : Σ a, ι a => Λ p.1) (fun p => d p.1 p.2) fun p => k p.1) :
    Small Λ (fun a => AnyHardCode.inGate (Ξ a) (d a)) fun a => j a + k a := .inGate' count.divides h

end AnyHardCode
