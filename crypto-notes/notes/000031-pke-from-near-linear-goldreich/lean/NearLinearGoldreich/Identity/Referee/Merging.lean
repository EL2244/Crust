import NearLinearGoldreich.Identity.Referee.Masks

/-! # One digest that stands in for any one of many strings

Such digests can be put side by side (`Serves.pair`) or on top of each other (`Serves.tree`), each time with new blocks.
The basic one adds up the messages of many lists, each with its own team of blocks (`Masks.serves`). This is the lemma
"One level" of Three XORs, without coefficients. -/
noncomputable section
namespace NearLinearGoldreich.Referee
open Finset Function Pke Pke.NormalForm

variable {A A' P P' α α' : Type} {f T T' m m' : ℕ} {x : A → P → α}

/-- With T blocks of f bits, one digest of m bits stands in for each of the strings `x a`. -/
def Serves (f T m : ℕ) (x : A → P → α) : Prop := ∃ ζ : P → (Fin T → V f) → V m, ∀ a, StandsIn ζ (x a)

/-- The blocks and the digest can be renamed, and the strings can be replaced by strings that they determine. -/
theorem serves_of_standsIn {ι Z : Type} [Fintype ι] [DecidableEq ι] [Fintype Z] {ζ : P → (ι → V f) → Z} (h : ∀ a, StandsIn ζ (x a))
    (few : Fintype.card ι ≤ T) (short : Fintype.card Z ≤ 2 ^ m) {x' : A' → P' → α'} (φ : P' → P)
    (determines : ∀ a', ∃ a, ∀ p q, x a (φ p) = x a (φ q) → x' a' p = x' a' q) : Serves f T m x' := by
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin T) := Embedding.nonempty_of_card_le (by simpa using few)
  obtain ⟨code⟩ : Nonempty (Z ↪ V m) := Embedding.nonempty_of_card_le (by simpa using short)
  refine ⟨fun p y => code (ζ (φ p) fun i => y (e i)), fun a' => ?_⟩
  obtain ⟨a, ha⟩ := determines a'
  refine le_trans (Via.le_via fun ω ω' eq => ?_) (((h a).team e.injective (fun ω : P' × (Fin T → V f) => φ ω.1) (fun _ => ())
    fun ω ω' eq _ => ⟨by rw [eq], rfl⟩).trans (sup_le_sup_right (Via.le_via fun ω ω' eq => ?_) _))
  all_goals simp only [Prod.mk.injEq, true_and] at eq ⊢
  exacts [⟨ha _ _ eq.1, eq.2⟩, ⟨code.injective eq.1, eq.2⟩]

theorem Serves.comap (h : Serves f T m x) (few : T ≤ T') (short : m ≤ m') {x' : A' → P' → α'} (φ : P' → P)
    (determines : ∀ a', ∃ a, ∀ p q, x a (φ p) = x a (φ q) → x' a' p = x' a' q) : Serves f T' m' x' :=
  let ⟨_, h⟩ := h
  serves_of_standsIn h (by simpa using few) (by simpa using Nat.pow_le_pow_right two_pos short) φ determines

/-- A string stands in for everything that it determines. -/
theorem serves_self (ζ : P → V m) (determines : ∀ a p q, ζ p = ζ q → x a p = x a q) : Serves f T m x :=
  ⟨fun p _ => ζ p, fun a => le_sup_of_le_left (Via.le_via fun _ _ eq =>
    Prod.ext (determines a _ _ (congrArg Prod.fst eq)) (congrArg Prod.snd eq :))⟩

/-- Two digests side by side stand in for any two strings together. -/
theorem Serves.pair {x' : A' → P → α'} (h : Serves f T m x) (h' : Serves f T' m' x') :
    Serves f (T + T') (m + m') fun (a : A × A') p => (x a.1 p, x' a.2 p) := by
  obtain ⟨ζ, h⟩ := h
  obtain ⟨ζ', h'⟩ := h'
  refine serves_of_standsIn (ι := Fin T ⊕ Fin T') (x := fun (a : A × A') p => (x a.1 p, x' a.2 p))
    (ζ := fun p y => (ζ p fun i => y (.inl i), ζ' p fun i => y (.inr i))) (fun a => ?_) (by simp) (by simp [pow_add]) id
    fun a => ⟨a, fun _ _ => id⟩
  have first := (h a.1).team Sum.inl_injective (fun ω : P × (Fin T ⊕ Fin T' → V f) => ω.1) (fun ω => x' a.2 ω.1)
    fun ω ω' eq _ => ⟨eq, by rw [eq]⟩
  have second := (h' a.2).team Sum.inr_injective (fun ω : P × (Fin T ⊕ Fin T' → V f) => ω.1) (fun ω => ζ ω.1 fun i => ω.2 (.inl i))
    fun ω ω' eq same => ⟨eq, congrArg₂ ζ eq (funext fun i => same _ fun _ => Sum.inl_ne_inr)⟩
  refine le_trans (Via.le_via ?_) (first.trans (sup_le (le_trans (Via.le_via ?_)
    (second.trans (sup_le_sup_right (Via.le_via ?_) _))) le_sup_right))
  all_goals simp only [Prod.mk.injEq]
  exacts [fun _ _ e => ⟨⟨e.1, e.2.1⟩, e.2.2⟩, fun _ _ e => ⟨e.2.1, e.1, e.2.2⟩, fun _ _ e => ⟨e.1.2, e.1.1, e.2⟩]

/-- Many inputs are replaced by their digests, all with the same blocks, and these by one digest with new blocks. -/
theorem Serves.tree (h : Serves f T m x) (h' : Serves f T' m' fun (b : A') (q : A' → V m) => q b) :
    Serves f (T + T') m' fun (a : A × A') (p : A' → P) => x a.1 (p a.2) := by
  obtain ⟨ζ, h⟩ := h
  obtain ⟨ζ', h'⟩ := h'
  refine serves_of_standsIn (ι := Fin T ⊕ Fin T') (x := fun (a : A × A') (p : A' → P) => x a.1 (p a.2))
    (ζ := fun p y => ζ' (fun b => ζ (p b) fun i => y (.inl i)) fun i => y (.inr i)) (fun a => ?_) (by simp) (by simp) id
    fun a => ⟨a, fun _ _ => id⟩
  have first := (h a.1).team Sum.inl_injective (fun ω : (A' → P) × (Fin T ⊕ Fin T' → V f) => ω.1 a.2) (fun _ => ())
    fun ω ω' eq _ => ⟨by rw [eq], rfl⟩
  have second := (h' a.2).team Sum.inr_injective (fun (ω : (A' → P) × (Fin T ⊕ Fin T' → V f)) b => ζ (ω.1 b) fun i => ω.2 (.inl i))
    (fun _ => ()) fun ω ω' eq same =>
      ⟨funext fun b => congrArg₂ ζ (congrFun eq b) (funext fun i => same _ fun _ => Sum.inl_ne_inr), rfl⟩
  refine le_trans (Via.le_via ?_) (first.trans (sup_le (second.trans (sup_le_sup_right (Via.le_via ?_) _)) le_sup_right))
  all_goals simp only [Prod.mk.injEq, true_and]
  all_goals exact fun _ _ => id

/-- A weighted sum over pairs in which the row c has weight 1 and the rest of the column c has weight 0. -/
theorem sum_pairs [Fintype A] [DecidableEq A] {c : A} {θ : A → A → F2} (row : ∀ a, θ c a = 1) (col : ∀ a, a ≠ c → θ a c = 0)
    (β : A → A → V m) : ∑ a, ∑ a', θ a a' • β a a' =
      ∑ a ∈ univ.erase c, ∑ a' ∈ univ.erase c, θ a a' • β a a' + (β c c + ∑ a' ∈ univ.erase c, β c a') := by
  rw [add_sum_erase _ (β c) (mem_univ c), ← sum_erase_add _ _ (mem_univ c)]
  refine congrArg₂ _ (sum_congr rfl fun a ha => ?_) (by simp only [row, one_smul])
  rw [← sum_erase_add _ _ (mem_univ c), col a (ne_of_mem_erase ha), zero_smul, add_zero]

/-- Some affine function is 1 at a and, if a' is another point, 0 at a'. -/
theorem exists_affine {j : ℕ} (a a' : V j) : ∃ θ : Option (Fin j) → F2,
    ∑ t, Option.elim t 1 a * θ t = 1 ∧ (a ≠ a' → ∑ t, Option.elim t 1 a' * θ t = 0) := by
  by_cases eq : a = a'
  · exact ⟨fun t => t.elim 1 0, by simp [Fintype.sum_option], fun ne => (ne eq).elim⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 eq
  refine ⟨fun t => t.elim (a' i) fun t => if t = i then 1 else 0, ?_, fun _ => ?_⟩
  · simpa [Fintype.sum_option] using F2.add_eq_one_iff.2 (Ne.symm hi)
  · simpa [Fintype.sum_option] using CharTwo.add_self_eq_zero (a' i)

/-- **One level.** The first messages of 2^j lists are added, so that the others mask each of them. A later message of a
list a then has a summand β a a' for every list a'. These are added with weights that are affine in the list c that the
referee asks for, and that remove the team of c from its own mask. -/
theorem Masks.serves {u l : ℕ} (M : Masks u l f) (j : ℕ) :
    Serves f (2 ^ j * M.k) (M.o + M.o' * (j + 1) * M.k) fun (c : V j) (p : V j → V l) => p c := by
  choose θ row col using @exists_affine j
  let first (p : V j → V l) (y : V j × Fin M.k → V f) (a : V j) := M.first (p a) fun i => y (a, i)
  let β (p : V j → V l) (y : V j × Fin M.k → V f) (i : Fin M.k) (a a' : V j) : V M.o' :=
    if a' = a then M.ofString (y (a, i)) (p a) else M.ofMask (y (a, i)) (first p y a')
  refine serves_of_standsIn (ι := V j × Fin M.k) (x := fun (c : V j) (p : V j → V l) => p c)
    (ζ := fun p y => (∑ a, first p y a, fun i t => ∑ a, ∑ a', θ a a' t • β p y i a a')) (fun c => ?_) (by simp)
    (by simp [← pow_mul, ← pow_add]) id fun a => ⟨a, fun _ _ => id⟩
  let weight (a a' : V j) : F2 := ∑ t, Option.elim t 1 c * θ a a' t
  have later (p y i) : ∑ a ∈ univ.erase c, ∑ a' ∈ univ.erase c, weight a a' • β p y i a a' +
      (M.ofString (y (c, i)) (p c) + M.ofMask (y (c, i)) (∑ a ∈ univ.erase c, first p y a)) =
      ∑ t, Option.elim t 1 c • ∑ a, ∑ a', θ a a' t • β p y i a a' := by
    have pairs := sum_pairs (c := c) (θ := weight) (row c) (fun a => col a c) (β p y i)
    rw [show β p y i c c = M.ofString (y (c, i)) (p c) from ite_eq_left rfl,
      sum_congr (f := β p y i c) rfl fun a ha => ite_eq_right (ne_of_mem_erase ha), ← map_sum] at pairs
    rw [← pairs]
    simp only [weight, sum_smul, smul_sum, mul_smul]
    exact ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm))).symm
  refine le_trans (Via.le_via fun ω ω' eq => ?_) ((M.standsIn.team (e := fun i => (c, i)) (Prod.mk_right_injective c)
    (fun ω : (V j → V l) × (V j × Fin M.k → V f) => (ω.1 c, ∑ a ∈ univ.erase c, first ω.1 ω.2 a,
      fun i => ∑ a ∈ univ.erase c, ∑ a' ∈ univ.erase c, weight a a' • β ω.1 ω.2 i a a')) (fun _ => ())
    fun ω ω' eq same => ⟨?_, rfl⟩).trans (sup_le_sup_right (Via.le_via fun ω ω' eq => ?_) _))
  · simpa using eq
  · have blocks (a) (ha : a ∈ univ.erase c) (i) : ω.2 (a, i) = ω'.2 (a, i) :=
      same _ fun _ e => ne_of_mem_erase ha (Prod.mk.inj e).1
    refine Prod.ext (congrFun eq c) (Prod.ext (sum_congr rfl fun a ha => ?_)
      (funext fun i => sum_congr rfl fun a ha => sum_congr rfl fun a' ha' => ?_))
    · simp only [first, eq, blocks a ha]
    · simp only [β, first, eq, blocks a ha, blocks a' ha']
  · simp only [Prod.mk.injEq] at eq
    refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (Prod.ext rfl eq.2)
    · exact (sum_erase_add _ (first ω.1 ω.2) (mem_univ c)).trans (eq.1.1.trans (sum_erase_add _ _ (mem_univ c)).symm)
    · exact (later ω.1 ω.2 i).trans ((sum_congr rfl fun t _ => congrArg _ (congrFun (congrFun eq.1.2 i) t)).trans (later ω'.1 ω'.2 i).symm)

end NearLinearGoldreich.Referee
