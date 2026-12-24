import AnyHardCode.Calculus.Sizes.Logic
import AnyHardCode.Calculus.Split

/-! # Crude sizes, over a field that grows

The other files of this folder are for Part IV, where the field is fixed and every factor counts. In Part II the field grows
with the code, and crude bounds are enough. So here the tactic `size` gets rules only for the basic constructions, and it
unfolds all the others. -/

noncomputable section
namespace AnyHardCode
open Complexity Finset

variable {α β : Type} {Λ f j k : α → ℕ} {ι κ : α → Type}

namespace Soft

theorem branch {c : α → Prop} (yes : Soft (fun p : {a // c a} => Λ p.1) (fun p => f p.1) fun p => k p.1)
    (no : Soft (fun p : {a // ¬c a} => Λ p.1) (fun p => f p.1) fun p => k p.1) : Soft Λ f k :=
  let ⟨⟨_, h, le⟩, _, h', le'⟩ := And.intro yes.exists_bound no.exists_bound
  (h.add h').of_le fun a => (em (c a)).elim (fun c => le_add_right (le ⟨a, c⟩)) fun c => le_add_left (le' ⟨a, c⟩)

theorem sumCases (f : ∀ a, ι a ⊕ κ a → ℕ) (s : ∀ a, ι a ⊕ κ a)
    (left : Soft (fun p : Σ a, ι a => Λ p.1) (fun p => f p.1 (.inl p.2)) fun p => k p.1)
    (right : Soft (fun p : Σ a, κ a => Λ p.1) (fun p => f p.1 (.inr p.2)) fun p => k p.1) : Soft Λ (fun a => f a (s a)) k :=
  let ⟨⟨_, h, le⟩, _, h', le'⟩ := And.intro left.exists_bound right.exists_bound
  (h.add h').of_le fun a => (s a).rec (fun i => le_add_right (le ⟨a, i⟩)) fun i => le_add_left (le' ⟨a, i⟩)

@[size] theorem length_sorted [∀ a, Coded (ι a)] {s : ∀ a, Finset (ι a)} (h : Soft Λ (fun a => #(s a)) k) :
    Soft Λ (fun a => (sorted (s a)).length) k := h.of_le (by simp)

@[size] theorem pow {m : ℕ} (h : Soft Λ f k) : Soft Λ (fun a => f a ^ m) fun a => m * k a := by
  induction m with
  | zero => exact const' 1
  | succ m ih => exact ih.mul' h fun _ => (Nat.succ_mul ..).ge

/-- One more factor `ν` covers all powers of `log ν`. -/
theorem exists_le_pow {ν : α → ℕ} {m : ℕ} (h : Soft (fun a => Nat.log 2 (ν a)) f fun a => m * Nat.log 2 (ν a))
    (pos : ∀ a, ν a ≠ 0) : ∃ C, ∀ a, f a ≤ C * ν a ^ (m + 1) := by
  obtain ⟨c, h⟩ := h
  obtain ⟨C, bound⟩ := (tendsto_pow_const_div_const_pow_of_one_lt c one_lt_two).bddAbove_range
  have slower (l : ℕ) : l ^ c ≤ ⌈C⌉₊ * 2 ^ l :=
    mod_cast (div_le_iff₀ (by positivity)).1 ((bound ⟨l, rfl⟩).trans (Nat.le_ceil C))
  refine ⟨(m + 2) ^ c * ⌈C⌉₊ * 2, fun a => (h a).trans ?_⟩
  have below := Nat.pow_log_le_self 2 (pos a)
  generalize Nat.log 2 (ν a) = l at below
  calc _ ≤ ((m + 2) * (l + 1)) ^ c * 2 ^ (m * l) := by gcongr; nlinarith
    _ ≤ (m + 2) ^ c * (⌈C⌉₊ * 2 ^ (l + 1)) * 2 ^ (m * l) := by grw [mul_pow, slower (l + 1)]
    _ = (m + 2) ^ c * ⌈C⌉₊ * 2 * (2 ^ l) ^ (m + 1) := by ring
    _ ≤ _ := by grw [below]

end Soft

/-- The two things that we count: the rounds, and the bits of the largest round. -/
inductive Derivation.Measure
  | rounds
  | bits

namespace Derivation
variable {F : Type} [Field F] [Fintype F] [Coded F] {A B : Line F} (d : A ⊢ B)

/-- Their values for a derivation. -/
def cost : Measure → ℕ
  | .rounds => d.length
  | .bits => (Iic d.length).sup fun i => (d.round i).size

theorem size_le_cost (i : ℕ) : (d.round i).size ≤ d.cost .bits := by
  wlog le : i ≤ d.length
  · exact d.done i (le_of_not_ge le) ▸ d.done _ le_rfl ▸ this d _ le_rfl
  exact le_sup (f := fun i => (d.round i).size) (mem_Iic.2 le)

theorem work_le_cost : d.work ≤ d.cost .rounds * d.cost .bits :=
  (sum_le_card_nsmul _ _ _ fun i _ => d.size_le_cost i).trans_eq (congrArg (· * _) (card_range _))

end Derivation

variable {F : α → Type} [∀ a, Field (F a)] [∀ a, Fintype (F a)] [∀ a, Coded (F a)] {A B C : ∀ a, Line (F a)}

/-! ## Lines -/

/-- A writing for the line has `Õ(2^k)` bits. -/
structure Line.Within (Λ : α → ℕ) (A : ∀ a, Line (F a)) (k : α → ℕ) : Prop where
  soft : Soft Λ (fun a => width (A a).Data) k

namespace Line.Within

attribute [size] soft

theorem pull (h : Line.Within Λ A k) (φ : β → α) (K : β → ℕ) (le : ∀ b, k (φ b) ≤ K b) :
    Line.Within (fun b => Λ (φ b)) (fun b => A (φ b)) K := ⟨h.soft.pull φ K le⟩

@[size] theorem clear (scalar : Soft Λ (fun a => width (F a)) k) : Line.Within Λ (fun a => clear (F a)) k := ⟨scalar⟩

@[size] theorem blank : Line.Within Λ (fun a => blank (F a)) fun _ => 0 := ⟨.const (width Unit)⟩

@[size] theorem literal {G X : α → Type} [∀ a, Group (G a)] [∀ a, Finite (G a)] [∀ a, Coded (G a)]
    [∀ a, MulAction (G a) (X a)] [∀ a, Finite (X a)] [∀ a, Coded (X a)] {H : ∀ a, Masking (G a)} {y₀ y₁ : ∀ a, X a}
    (field : Count Λ F j) (h : Soft Λ (fun a => width (X a)) k) :
    Line.Within Λ (fun a => literal (F a) (H a) (y₀ a) (y₁ a)) fun a => j a + k a :=
  ⟨show Soft Λ (fun a => width (Tuple fun _ : F a => X a)) _ by size⟩

@[size] theorem gate [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)] {Ξ : ∀ a, Gate (F a) (ι a)} {A : ∀ a, ι a → Line (F a)}
    (scalar : Soft Λ (fun a => width (F a)) k) (count : Count Λ ι j)
    (h : Line.Within (fun p : Σ a, ι a => Λ p.1) (fun p => A p.1 p.2) fun p => k p.1) :
    Line.Within Λ (fun a => gate (Ξ a) (A a)) fun a => j a + k a :=
  ⟨show Soft Λ (fun a => width (F a × Tuple fun i => (A a i).Data)) _ by size⟩

@[size] theorem cond {b : α → Bool} (hA : Line.Within Λ A k) (hB : Line.Within Λ B k) :
    Line.Within Λ (fun a => cond (b a) (A a) (B a)) k :=
  ⟨(hA.soft.add hB.soft).of_le fun a => (b a).rec le_add_self le_self_add⟩

@[size] theorem sumElim {A : ∀ a, ι a → Line (F a)} {B : ∀ a, κ a → Line (F a)} {s : ∀ a, ι a ⊕ κ a}
    (hA : Line.Within (fun p : Σ a, ι a => Λ p.1) (fun p => A p.1 p.2) fun p => k p.1)
    (hB : Line.Within (fun p : Σ a, κ a => Λ p.1) (fun p => B p.1 p.2) fun p => k p.1) :
    Line.Within Λ (fun a => Sum.elim (A a) (B a) (s a)) k :=
  ⟨.sumCases (fun a s => width (Sum.elim (A a) (B a) s).Data) s hA.soft hB.soft⟩

end Line.Within

/-! ## Derivations -/

/-- The derivation costs `Õ(2^k)` by the measure `μ`. -/
structure Derivation.Within (Λ : α → ℕ) (d : ∀ a, A a ⊢ B a) (μ : Measure) (k : α → ℕ) : Prop where
  soft : Soft Λ (fun a => (d a).cost μ) k

namespace Derivation.Within
variable {μ : Measure} {d : ∀ a, A a ⊢ B a}

theorem pull (h : Within Λ d μ k) (φ : β → α) (K : β → ℕ) (le : ∀ b, k (φ b) ≤ K b) :
    Within (fun b => Λ (φ b)) (fun b => d (φ b)) μ K := ⟨h.soft.pull φ K le⟩

theorem of_size_le (h : Soft Λ f k) (le : ∀ a i, ((d a).round i).size ≤ f a) : Within Λ d .bits k :=
  ⟨h.of_le fun a => Finset.sup_le fun i _ => le a i⟩

@[size] theorem cast {A' B' : ∀ a, Line (F a)} {source : ∀ a, A a = A' a} {target : ∀ a, B a = B' a} (h : Within Λ d μ k) :
    Within Λ (fun a => (d a).cast (source a) (target a)) μ k := ⟨h.soft⟩

@[size] theorem trans {d' : ∀ a, B a ⊢ C a} (h : Within Λ d μ k) (h' : Within Λ d' μ k) :
    Within Λ (fun a => d a ≫ d' a) μ k := by
  cases μ
  · exact ⟨h.soft.add h'.soft⟩
  · refine of_size_le (h.soft.add h'.soft) fun a i => ?_
    dsimp only [Derivation.trans]
    split_ifs
    exacts [le_add_right (size_le_cost ..), le_add_left (size_le_cost ..)]

@[size] theorem dite {c : α → Prop} [∀ a, Decidable (c a)] {d : ∀ a, c a → (A a ⊢ B a)} {d' : ∀ a, ¬c a → (A a ⊢ B a)}
    (yes : Within (fun p : {a // c a} => Λ p.1) (fun p => d p.1 p.2) μ fun p => k p.1)
    (no : Within (fun p : {a // ¬c a} => Λ p.1) (fun p => d' p.1 p.2) μ fun p => k p.1) :
    Within Λ (fun a => if h : c a then d a h else d' a h) μ k :=
  ⟨.branch (yes.soft.of_le fun p => by rw [dite_eq_left p.2]) (no.soft.of_le fun p => by rw [dite_eq_right p.2])⟩

@[size] theorem sumCases {A B : ∀ a, ι a ⊕ κ a → Line (F a)} {d : ∀ a i, A a (.inl i) ⊢ B a (.inl i)}
    {d' : ∀ a i, A a (.inr i) ⊢ B a (.inr i)} {s : ∀ a, ι a ⊕ κ a}
    (h : Within (fun p : Σ a, ι a => Λ p.1) (fun p => d p.1 p.2) μ fun p => k p.1)
    (h' : Within (fun p : Σ a, κ a => Λ p.1) (fun p => d' p.1 p.2) μ fun p => k p.1) :
    Within Λ (fun a => (s a).casesOn (motive := fun s => A a s ⊢ B a s) (d a) (d' a)) μ k :=
  ⟨.sumCases (fun a s => (s.casesOn (motive := fun s => A a s ⊢ B a s) (d a) (d' a)).cost μ) s h.soft h'.soft⟩

variable {R : ∀ a, Round (F a)} {L : ∀ a, ℕ → Line (F a)} {step : ∀ a (i : Fin (f a)), L a i ⊢ L a (i + 1)}
  [∀ a, Fintype (ι a)] [∀ a, Coded (ι a)] {Ξ : ∀ a, Gate (F a) (ι a)} {X Y : ∀ a, ι a → Line (F a)}
  {input : ∀ a i, X a i ⊢ Y a i}

/-! ### The number of rounds -/

@[size] theorem rounds_ofEq {same : ∀ a, A a = B a} : Within Λ (fun a => ofEq (same a)) .rounds fun _ => 0 := ⟨.const 0⟩

@[size] theorem rounds_ofRound {source : ∀ a, (R a).premise = A a} {target : ∀ a, (R a).conclusion = B a} :
    Within Λ (fun a => ofRound (R a) (source a) (target a)) .rounds fun _ => 0 := ⟨.const 1⟩

@[size] theorem rounds_iterate (count : Soft Λ f j)
    (h : Within (fun p : Σ a, Fin (f a) => Λ p.1) (fun p => step p.1 p.2) .rounds fun p => k p.1) :
    Within Λ (fun a => iterate (L a) (f a) (step a)) .rounds fun a => j a + k a :=
  let ⟨_, bound, le⟩ := h.soft.exists_bound
  ⟨(count.mul (bound.add (.const' 1))).of_le fun a =>
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (Finset.sup_le fun i _ => le ⟨a, i⟩))⟩

@[size] theorem rounds_inGate (h : Within (fun p : Σ a, ι a => Λ p.1) (fun p => input p.1 p.2) .rounds fun p => k p.1) :
    Within Λ (fun a => inGate (Ξ a) (input a)) .rounds k :=
  let ⟨_, bound, le⟩ := h.soft.exists_bound
  ⟨(bound.add (.const' 1)).of_le fun a => Nat.succ_le_succ (Finset.sup_le fun i _ => le ⟨a, i⟩)⟩

/-- Polynomially many shares are added in logarithmically many rounds. -/
@[size] theorem rounds_contract (count : Count Λ ι fun a => 15 * Λ a) :
    Within Λ (fun a => contract (ι a) (A a)) .rounds fun _ => 0 := by
  have : Soft Λ (fun a => Nat.log 2 (Fintype.card (ι a))) fun _ => 0 := count.card.log.weaken 4 (by omega) fun _ => le_rfl
  size

/-! ### The bits of a round -/

@[size] theorem bits_ofEq {same : ∀ a, A a = B a} (h : Line.Within Λ B k) : Within Λ (fun a => ofEq (same a)) .bits k :=
  of_size_le (h.soft.add h.soft) fun _ _ => le_rfl

theorem bits_ofRound {source : ∀ a, (R a).premise = A a} {target : ∀ a, (R a).conclusion = B a}
    (h : Soft Λ (fun a => (R a).size) k) (last : Line.Within Λ (fun a => (R a).conclusion) k) :
    Within Λ (fun a => ofRound (R a) (source a) (target a)) .bits k :=
  of_size_le (h.add (last.soft.add last.soft)) fun _ i => i.casesOn le_self_add fun _ => le_add_self

@[size] theorem bits_convert {f : ∀ a, (A a).Data → Law (B a).Data}
    {holds : ∀ a v d, (A a).Holds v d → ∀ d' ∈ (f a d).support, (B a).Holds v d'} (hA : Line.Within Λ A k)
    (hB : Line.Within Λ B k) : Within Λ (fun a => convert (A a) (B a) (f a) (holds a)) .bits k :=
  bits_ofRound (hA.soft.add hA.soft) hB

@[size] theorem bits_add {source : ∀ a, (Round.add (C a)).premise = A a} {target : ∀ a, (Round.add (C a)).conclusion = B a}
    (h : Line.Within Λ C k) : Within Λ (fun a => ofRound (.add (C a)) (source a) (target a)) .bits k :=
  bits_ofRound ((h.soft.pair h.soft).add h.soft) h

@[size] theorem bits_iterate (h : Within (fun p : Σ a, Fin (f a) => Λ p.1) (fun p => step p.1 p.2) .bits fun p => k p.1)
    (last : Line.Within Λ (fun a => L a (f a)) k) : Within Λ (fun a => iterate (L a) (f a) (step a)) .bits k := by
  obtain ⟨_, bound, le⟩ := h.soft.exists_bound
  refine of_size_le (bound.add (last.soft.add last.soft)) fun a i => ?_
  dsimp only [iterate, inTurn]
  split_ifs
  exacts [le_add_right ((size_le_cost ..).trans (le ⟨a, _⟩)), le_add_self]

@[size] theorem bits_inGate (scalar : Soft Λ (fun a => width (F a)) k) (count : Count Λ ι j)
    (h : Within (fun p : Σ a, ι a => Λ p.1) (fun p => input p.1 p.2) .bits fun p => k p.1) :
    Within Λ (fun a => inGate (Ξ a) (input a)) .bits fun a => j a + k a := by
  obtain ⟨b, bound, le⟩ := h.soft.exists_bound
  have : Line.Within (fun p : Σ a, ι a => Λ p.1) (fun p => Y p.1 p.2) fun p => k p.1 :=
    ⟨h.soft.of_le fun p => le_of_add_le_left ((input p.1 p.2).done _ le_rfl ▸ size_le_cost .. : (Round.id _).size ≤ _)⟩
  refine of_size_le (f := fun a => Fintype.card (ι a) * (b a + 2) + (2 * width (F a) + 4) + 2 * width (gate (Ξ a) (Y a)).Data)
    (by size) fun a i => ?_
  dsimp only [inGate]
  split_ifs
  · refine le_add_right ((Round.size_inGate ..).trans (Nat.add_le_add_right (sum_le_card_nsmul _ _ _ fun x _ => ?_) _))
    exact Nat.add_le_add_right ((size_le_cost ..).trans (le ⟨a, x⟩)) 2
  · exact le_add_left (two_mul _).ge

@[size] theorem bits_contract (scalar : Soft Λ (fun a => width (F a)) k) (count : Count Λ ι j) (h : Line.Within Λ A k) :
    Within Λ (fun a => contract (ι a) (A a)) .bits fun a => j a + k a := by size

@[size] theorem bits_ofGadget {M Q R : α → Type} [∀ a, Coded (M a)] [∀ a, Coded (Q a)] [∀ a, Coded (R a)] [∀ a, Finite (Q a)]
    [∀ a, Finite (R a)] {ask : ∀ a, F a → Law (M a × Q a)} {relay : ∀ a, (A a).Data → Law (Q a)}
    {reply : ∀ a, F a → Q a → Law (R a)} {read : ∀ a, M a → R a → Law (B a).Data}
    {gadget : ∀ a, IsGadget (A a) (B a) (ask a) (relay a) (reply a) (read a)} (scalar : Soft Λ (fun a => width (F a)) k)
    (field : Count Λ F j) (hQ : Soft Λ (fun a => width (Q a)) k) (hR : Soft Λ (fun a => width (R a)) k)
    (hB : Line.Within Λ B k) :
    Within Λ (fun a => ofGadget (A a) (B a) (ask a) (relay a) (reply a) (read a) (gadget a)) .bits fun a => j a + k a :=
  have round : Soft Λ (fun a => width (Tuple fun _ : F a => Q a) + width (F a × Tuple fun _ : F a => R a))
    fun a => j a + k a := by size
  trans (B := fun a => ⋁ _ : F a, B a) (bits_ofRound round (show Line.Within Λ (fun a => ⋁ _ : F a, B a) _ by size)) (by size)

/-! ### Cases and products

These too follow by unfolding. We do it once, since they are large and often used. -/

variable {m : α → ℕ} {τ : α → Type} [∀ a, Fintype (κ a)] [∀ a, Coded (κ a)] [∀ a, Fintype (τ a)] [∀ a, Coded (τ a)]
  {Ξ' : ∀ a, Gate (F a) (κ a)} {Θ : ∀ a, Gate (F a) (τ a)} {X' : ∀ a, κ a → Line (F a)} {i : ∀ a, ι a} {l : ∀ a, τ a → ι a}
  {r : ∀ a, τ a → κ a}
  {maps : ∀ a s c s' c', (Ξ a).Shares s c → (Ξ' a).Shares s' c' → (Θ a).Shares (s * s') fun t => c (l a t) * c' (r a t)}

@[size] theorem rounds_split (field : Count Λ F Λ) : Within Λ (fun a => split (Ξ a) (X a) (i a)) .rounds fun _ => 0 := by size

@[size] theorem bits_split (scalar : Soft Λ (fun a => width (F a)) k) (field : Count Λ F Λ) (count : Count Λ ι j)
    (h : Line.Within (fun p : Σ a, ι a => Λ p.1) (fun p => X p.1 p.2) fun p => k p.1) :
    Within Λ (fun a => split (Ξ a) (X a) (i a)) .bits fun a => 2 * Λ a + j a + k a := by size

@[size] theorem rounds_products (field : Count Λ F Λ) (count : Count Λ ι fun a => 15 * Λ a)
    (count' : Count Λ κ fun a => 15 * Λ a) :
    Within Λ (fun a => products (Ξ a) (Ξ' a) (Θ a) (X a) (X' a) (l a) (r a) (maps a)) .rounds fun _ => 0 := by size

@[size] theorem bits_products (scalar : Soft Λ (fun a => width (F a)) k) (field : Count Λ F Λ) (count : Count Λ ι j)
    (count' : Count Λ κ j) (terms : Count Λ τ m)
    (h : Line.Within (fun p : Σ a, ι a => Λ p.1) (fun p => X p.1 p.2) fun p => k p.1)
    (h' : Line.Within (fun p : Σ a, κ a => Λ p.1) (fun p => X' p.1 p.2) fun p => k p.1) :
    Within Λ (fun a => products (Ξ a) (Ξ' a) (Θ a) (X a) (X' a) (l a) (r a) (maps a))
      .bits fun a => max (2 * j a) (2 * Λ a + m a) + k a := by size

end Derivation.Within

end AnyHardCode
