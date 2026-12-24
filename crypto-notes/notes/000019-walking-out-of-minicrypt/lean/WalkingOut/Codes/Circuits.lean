import WalkingOut.Codes.PolynomialTime

/-!
# Circuits of one polynomial size for all fields

Give a machine the numbers `n`, `k` and `λ`, and the tables of the field: its sums, its products and the bits of its
elements. This input has size `poly(n, q, λ)`. So whatever the machine does in polynomial time can be done by circuits
of that size, with the tables wired in.

A bound `size ^ c` is stated for all large `c`, so that several bounds can be combined by `filter_upwards`.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Filter
open Fintype (card)

/-- The parameters of the walk on codes. Where `λ` plays no part, it is 0. -/
structure Parameters : Type 1 where
  F : Type
  [field : Field F] [fintype : Fintype F] [bits : Bits F] [faithful : Faithful F]
  (n k lam : ℕ)
  [lt : Fact (k < n)]

/-- A finite type whose elements are written as the numbers below its size can be listed. -/
theorem listed_of_card.{u} {α : Type u} {e : α → Complexity.Tree} {X : α → Type} [∀ a, Finite (X a)]
    (h : PTime e fun a => Nat.card (X a)) : @Listed α e X (fun _ => .ofFinite _) _ :=
  letI (a : α) := Coded.ofFinite (X a)
  .of_range (φ := fun a => Finite.equivFin (X a)) (fun _ _ => rfl) (Listed.fin h) fun a i =>
    iff_of_true (mem_allOf i) ((Finite.equivFin (X a)).surjective i)

namespace Parameters
attribute [instance] field fintype bits faithful lt

instance (p : Parameters) : Coded p.F := .ofFinite _
instance (p : Parameters) : Coded (Idx p.F) := .ofFinite _

/-- All circuits have size polynomial in this number. -/
abbrev size (p : Parameters) : ℕ := p.n + card p.F + len p.F + p.lam

theorem two_le_size (p : Parameters) : 2 ≤ p.size := by
  have : 1 < card p.F := Fintype.one_lt_card
  unfold size
  omega

/-! ## What a machine is given -/

/-- The numbers, in unary. -/
def numbers (p : Parameters) : Complexity.Tree := enc ((p.n, p.k, p.lam), Nat.card p.F, len p.F)

/-- The tables of the field. -/
def tables (p : Parameters) : Complexity.Tree :=
  enc (((0 : p.F), fun x : p.F × p.F => x.1 + x.2), ((1 : p.F), fun x : p.F × p.F => x.1 * x.2),
    fun x : p.F × Idx p.F => bit x.2 x.1)

/-- The input of a machine that works for all fields. -/
def encoding (p : Parameters) : Complexity.Tree := .node p.numbers p.tables

theorem ptree_numbers : PTree encoding numbers := PTree.self.fst
theorem ptree_tables : PTree encoding tables := PTree.self.snd

@[ptime] theorem ptime_n : PTime encoding fun p => p.n := ptree_numbers.fst.fst
@[ptime] theorem ptime_k : PTime encoding fun p => p.k := ptree_numbers.fst.snd.fst
@[ptime] theorem ptime_lam : PTime encoding fun p => p.lam := ptree_numbers.fst.snd.snd

theorem listed_elements : Listed numbers fun p => p.F := listed_of_card (PTree.self (e := numbers)).snd.fst
theorem listed_positions : Listed numbers fun p => Idx p.F := listed_of_card (PTree.self (e := numbers)).snd.snd

/-- Sums and products are looked up. -/
@[ptime] theorem arithmetic : PRing encoding fun p => p.F :=
  have listed : Listed encoding fun p => p.F := listed_elements.pull id ptree_numbers
  { listed
    add := ⟨listed.bounded, ptree_tables.fst.fst,
      PTime.unlam (f := fun (p : Parameters) (x : p.F × p.F) => x.1 + x.2) ptree_tables.fst.snd⟩
    mul := ⟨listed.bounded, ptree_tables.snd.fst.fst,
      PTime.unlam (f := fun (p : Parameters) (x : p.F × p.F) => x.1 * x.2) ptree_tables.snd.fst.snd⟩ }

/-- So are the bits of an element. -/
@[ptime] theorem written : PSpace encoding fun p => p.F :=
  pspace_of_listed arithmetic.listed (listed_positions.pull id ptree_numbers)
    (PTime.unlam (f := fun (p : Parameters) (x : p.F × Idx p.F) => bit x.2 x.1) ptree_tables.snd.snd)

@[ptime] theorem ptime_size : PTime encoding fun p => p.size := by
  unfold size
  ptime

/-- The input has polynomial size. -/
theorem encoding_is_short : PBound (fun p : Parameters => enc p.size) fun p => p.encoding.size := by
  have number {m : Parameters → ℕ} (le : ∀ p, m p ≤ p.size) : PSize (fun p : Parameters => enc p.size) m :=
    ((PTime.pbound (n := size) PTree.self).of_le le).size_enc_nat
  have short_numbers : PBound (fun p : Parameters => enc p.size) fun p => p.numbers.size := by
    refine ((number ?_).pair ((number ?_).pair (number ?_))).pair ((number ?_).pair (number ?_))
    all_goals exact fun p => by have := p.lt.out; simp only [size, Nat.card_eq_fintype_card]; omega
  have short_tables : PBound numbers fun p => p.tables.size := by
    have := listed_elements
    have := listed_positions
    exact Bounded.psize (by ptime) _
  exact ((PBound.size.add short_tables).add (.const 1)).pull_of_size id short_numbers

/-! ## From polynomial time to circuits -/

/-- A number that is polynomial in the input is at most a power of `size`. -/
theorem le_pow (f : Parameters → ℕ) (bound : PBound encoding f := by ptime) : ∀ᶠ c in atTop, ∀ p, f p ≤ p.size ^ c := by
  obtain ⟨c, le⟩ := (bound.pull_of_size id encoding_is_short).exists_le_pow two_le_size
  filter_upwards [eventually_ge_atTop c] with d large p
  exact (le p).trans (Nat.pow_le_pow_right (Nat.le_of_succ_le p.two_le_size) large)

/-- **A map that takes polynomial time has circuits of one polynomial size for all fields.** Any short data `d` can be
wired into them. -/
theorem hasCirc {D X Y : Parameters → Type} [∀ p, Coded (D p)] [∀ p, Coded (X p)] [∀ p, Bits (X p)]
    [∀ p, Coded (Idx (X p))] [∀ p, Coded (Y p)] [∀ p, Bits (Y p)] [∀ p, Coded (Idx (Y p))] (f : ∀ p, D p → X p → Y p)
    (time : PTime (ext (ext encoding D) fun x => X x.1) (fun x => f x.1.1 x.1.2 x.2) := by ptime)
    (data : Bounded encoding D := by ptime) (input : PSpace encoding X := by ptime)
    (output : PSpace encoding Y := by ptime) : ∀ᶠ c in atTop, ∀ p d, HasCirc (f p d) (p.size ^ c) := by
  obtain ⟨s, polynomial, circuit⟩ := circuits_of_ptime f time data input output
  filter_upwards [le_pow s polynomial] with c le p d using (circuit p d).mono (le p)

/-- The same for all the steps of a conversation. -/
theorem sized {r : Parameters → ℕ} {A B I Q R : Parameters → Type}
    [∀ p, Coded (A p)] [∀ p, Coded (B p)] [∀ p, Coded (I p)] [∀ p, Coded (Q p)] [∀ p, Coded (R p)]
    [∀ p, Bits (A p)] [∀ p, Bits (B p)] [∀ p, Bits (I p)] [∀ p, Bits (Q p)] [∀ p, Bits (R p)] [∀ p, Coded (Idx (A p))]
    [∀ p, Coded (Idx (B p))] [∀ p, Coded (Idx (I p))] [∀ p, Coded (Idx (Q p))] [∀ p, Coded (Idx (R p))]
    {C : ∀ p, Conversation (r p) (A p) (B p) (I p) (Q p) (R p)} (time : PConversation encoding C)
    (rounds : PTime encoding r := by ptime) (hA : PSpace encoding A := by ptime) (hB : PSpace encoding B := by ptime)
    (hI : PSpace encoding I := by ptime) (hQ : PSpace encoding Q := by ptime) (hR : PSpace encoding R := by ptime) :
    ∀ᶠ c in atTop, ∀ p, (C p).Sized (p.size ^ c) := by
  obtain ⟨s, polynomial, sized⟩ := time.sized rounds hA hB hI hQ hR
  filter_upwards [le_pow s polynomial] with c le p using sized p _ (le p)

end Parameters

/-- **Every step of a run has a circuit of size `poly(n, q)`.** -/
theorem onCodes_sized : ∀ᶠ c in atTop, ∀ p : Parameters, (onCodes p.F p.n p.k).Sized (p.size ^ c) :=
  Parameters.sized (onCodes_polynomial Parameters.arithmetic Parameters.ptime_n Parameters.ptime_k)

end WalkingOut
