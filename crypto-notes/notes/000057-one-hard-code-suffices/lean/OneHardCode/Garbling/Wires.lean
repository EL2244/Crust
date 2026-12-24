import OneHardCode.Garbling.Gates

/-!
# Garbled programs on common input wires

Run several garbled programs on affine functions of one input `x`. Their first masks add up to a polynomial of degree `t` in `x`.
Its coefficients go on the *input wires*, one for each monomial, added to the coefficients of another polynomial, the *cover*. If
the cover looks uniform, then the whole list looks like a fresh sample, given the traces.

Lemmas 15.10 and 15.15 both use this construction. They differ in how they arrange that the programs cancel the cover.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Fintype

variable {P K K' J V M ι : Type} [AddCommGroup P] [AddCommGroup V] {noise : Set V} {uniform : Prop} {t a c : ℕ} {ε δ : ℝ}

/-- One long list, which holds the input wires and the list of each program. -/
def joinLists (x : (J → ι → V) × (M → V)) : M ⊕ J × ι → V := Sum.elim x.2 fun i => x.1 i.1 i.2

theorem joinLists_affine : Affine (joinLists : (J → ι → V) × (M → V) → _) := by unfold joinLists; affine

variable [Fintype K] [Fintype J] [Finite V]

theorem law_joinLists [Finite ι] [Finite M] : law (joinLists : (J → ι → V) × (M → V) → _) = unif _ :=
  law_onto (fun Λ => ⟨(fun j i => Λ (.inr (j, i)), fun B => Λ (.inl B)), by funext i; cases i <;> rfl⟩) joinLists_affine

variable [Module F2 V]

/-- First make the cover uniform, so that it swallows the masks. Then each garbled program stands alone. -/
theorem Garbled.looksLike_covered [Finite M] {f : P → (K' → F2) → V} (G : Garbled noise uniform f t a c ε)
    (masks : (J → G.Coins) → M → V) (y : J → K' → F2) {μ : Law ((J → P) × (M → V))} (covers : LooksLike δ μ (unif _)) :
    LooksLike (((card J * 2 ^ a : ℕ) + 1) * δ + 2 * (card J * ε))
      (μ.bind fun z => (G.coins.iid J).map fun ω =>
        (fun j => G.trace (ω j) (z.1 j) (y j), fun j => G.list (ω j) (z.1 j), z.2 + masks ω))
      ((G.ideal.iid J).prod (unif (M → V))) := by
  obtain ⟨data, near⟩ := covers
  have lists := G.list_affine
  have cover := Near.bind (G.coins.iid J) fun ω _ => near.map_ands <|
    (Ands.pi fun j => (G.efficient (ω j) (y j)).pre fun z : (J → P) × (M → V) => z.1 j).pair
      (.affine fun z : (J → P) × (M → V) => (fun j => G.list (ω j) (z.1 j), z.2 + masks ω))
  have programs := LooksLike.bind data fun p =>
    LooksLike.with_coin (X := fun (ω : J → G.Coins) _ j => G.list (ω j) (p j)) (fun _ => .pi fun j => G.secure (p j) (y j))
      (unif (M → V))
  refine programs.of_near (cover.congr (by reorder) ?_)
  nest
  exact (Law.bind_comm _ data _).trans <| data.bind_congr fun p => (G.coins.iid J).bind_congr fun ω =>
    law_shift (masks ω) fun C => (fun j => G.trace (ω j) (p j) (y j), fun j => G.list (ω j) (p j), C)

/-- **A wire system** for copies `j` of the program `f`, each with its own `view` of the input. Its list is made from a pair `z`:
the public data of each copy, and the cover. -/
structure WireSystem (noise : Set V) (uniform : Prop) (f : P → (K' → F2) → V) (view : J → (K → F2) → K' → F2) (t a c : ℕ) (ε : ℝ)
    extends ListLaw V uniform a where
  Coins : Type
  coins : Law Coins
  list : Coins → (J → P) × (Monomial K t → V) → Entry → V
  input : Monomial K t → Entry
  trace : Coins → J → P → (K' → F2) → (Entry → V) → V
  /-- The live input wires and the traces add up to the value of the cover plus the outputs. -/
  correct : ∀ ω z x, codeword (fun B => list ω z (input B)) (monomials x) + ∑ j, trace ω j (z.1 j) (view j x) (list ω z) =
    codeword z.2 (monomials x) + ∑ j, f (z.1 j) (view j x)
  short : ∀ ω ∈ coins.support, ∀ j p y, Short noise (2 ^ c) (trace ω j p y)
  /-- If the cover looks uniform given the public data, then the list looks fresh given one trace of each copy. -/
  secure : ∀ (y : J → K' → F2) {δ} {μ : Law ((J → P) × (Monomial K t → V))}, LooksLike δ μ (unif _) →
    LooksLike (2 ^ a * (δ + ε)) (μ.bind fun z => coins.map fun ω => (fun j => trace ω j (z.1 j) (y j), list ω z)) ideal

/-- A sharing with `2 ^ (t + 1)` shares gives a wire system whose input wires are the monomials of degree `t`. -/
theorem Sharing.wireSystem [Fintype K'] {f : P → (K' → F2) → V} {view : J → (K → F2) → K' → F2}
    (S : Sharing noise uniform (t + 1) a c ε) (h : Computes f a c) (views : ∀ j, Affine (view j)) (copies : card J ≤ 2 ^ a)
    (inputs : card (Monomial K t) ≤ 2 ^ a) (few : card (Monomial K' (t + 1)) ≤ 2 ^ c) (large : 100 ≤ c) (le : c ≤ a) :
    Nonempty (WireSystem noise uniform f view t (8 * a) (7 * c) ε) := by
  obtain ⟨G⟩ := S.garble h few large le
  have entries := G.card_le
  have nonneg := S.nonneg
  choose masks masks_eq using fun ω : J → G.Coins =>
    (Degree.sum Finset.univ fun j _ => (G.degree (ω j)).comp (views j)).exists_coefficients
  refine ⟨{
    Entry := Monomial K t ⊕ J × G.Entry
    card_le := by simp only [card_prod, card_sum]; count_bits
    ideal := ((G.ideal.iid J).prod (unif _)).map joinLists
    ideal_eq := fun h => by rw [G.ideal_eq h, ← unif_fun, unif_prod_unif]; exact law_joinLists
    Coins := J → G.Coins
    coins := G.coins.iid J
    list := fun ω z => joinLists (fun j => G.list (ω j) (z.1 j), z.2 + masks ω)
    input := .inl
    trace := fun ω j p y Λ => G.trace (ω j) p y fun i => Λ (.inr (j, i))
    correct := fun ω z x => ?_
    short := fun ω drawn j p y => (G.short _ (Law.mem_support_pi.1 drawn j) p y).within _
    secure := fun y δ μ covers => ?_ }⟩
  · change codeword (z.2 + masks ω) _ + ∑ j, G.trace _ _ _ (G.list (ω j) (z.1 j)) = _
    simp only [G.correct, codeword_add_left, masks_eq, Finset.sum_add_distrib, add_assoc, add_add_cancel_left]
  · refine ((G.looksLike_covered masks y covers).map
      (fun F j (Λ : Monomial K t ⊕ J × G.Entry → V) => F j fun i => Λ (.inr (j, i)))
      joinLists (by affine) joinLists_affine).mono ?_
    have := covers.nonneg
    rw [mul_add _ δ]
    exact add_le_add (by count_bits) (by count_bits)

end OneHardCode.Planting
