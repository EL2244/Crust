import EKEX.Cost

/-! # Writing data as few field elements -/

noncomputable section
namespace EKEX.Size
open Complexity Matrix Finset
variable {p : ℕ} [Modulus p] {X Y : Type} [Bits X] [Bits Y] {S : X → Prop} {T : Y → Prop} {n m s t k : ℕ}

theorem rewire {A B : Type} [Finite A] [Finite B] (e : B → A) : HasCirc (fun z : A → X => z ∘ e) 0 :=
  Circuit.recode (f := fun z : A → X => z) Circuit.input fun j => ⟨⟨e j.1, j.2⟩, fun _ => rfl⟩

/-- Circuits of `s` gates write every `x` in `S` as at most `n` field elements, and read it back. -/
def Packs (p : ℕ) [Modulus p] (S : X → Prop) (n s : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (pack : X → K → ZMod p) (unpack : (K → ZMod p) → X),
    Fintype.card K ≤ n ∧ HasCirc pack s ∧ HasCirc unpack s ∧ ∀ x, S x → unpack (pack x) = x

namespace Packs

theorem mono : Packs p S n s → n ≤ m → s ≤ t → Packs p S m t
  | ⟨K, _, f, g, size, hf, hg, back⟩, more, slower => ⟨K, _, f, g, size.trans more, Circuit.mono hf slower, Circuit.mono hg slower, back⟩

theorem vector (K : Type) [Fintype K] : Packs p (fun _ : K → ZMod p => True) (Fintype.card K) 0 :=
  ⟨K, _, id, id, le_rfl, Circuit.input, Circuit.input, fun _ _ => rfl⟩

/-- Write `f x` in place of `x`. -/
theorem via (h : Packs p T n s) (t : ℕ) (f : X → Y) (g : Y → X) (hf : HasCirc f t) (hg : HasCirc g t)
    (ok : ∀ x, S x → T (f x) ∧ g (f x) = x) : Packs p S n (s + t) :=
  have ⟨K, _, _, _, size, hp, hu, back⟩ := h
  ⟨K, _, _, _, size, Circuit.after hp _ hf, add_comm t s ▸ Circuit.after hg _ hu, fun x hx => (congrArg g (back _ (ok x hx).1)).trans (ok x hx).2⟩

theorem prod : Packs p S n s → Packs p T m t → Packs p (fun x : X × Y => S x.1 ∧ T x.2) (n + m) (s + t)
  | ⟨K, _, f, g, size, hf, hg, back⟩, ⟨K', _, f', g', size', hf', hg', back'⟩ =>
    ⟨K ⊕ K', inferInstance, fun x => Sum.elim (f x.1) (f' x.2), fun v => (g (v ∘ Sum.inl), g' (v ∘ Sum.inr)),
      Fintype.card_sum.trans_le (add_le_add size size'),
      Circuit.mono (Circuit.after Circuit.join _ (Circuit.pair (Circuit.after hf _ Circuit.fst) (Circuit.after hf' _ Circuit.snd))) (by omega),
      Circuit.pair (Circuit.after hg _ (rewire Sum.inl))
        (Circuit.after hg' _ (rewire Sum.inr)),
      fun x h => Prod.ext (back _ h.1) (back' _ h.2)⟩

theorem pi (J : Type) [Fintype J] : Packs p S n s → Packs p (fun x : J → X => ∀ j, S (x j)) (Fintype.card J * n) (Fintype.card J * s)
  | ⟨K, _, f, g, size, hf, hg, back⟩ =>
    ⟨J × K, inferInstance, fun x k => f (x k.1) k.2, fun v j => g fun k => v (j, k), (Fintype.card_prod ..).trans_le (Nat.mul_le_mul_left _ size),
      Circuit.recode (Circuit.table (fun (x : J → X) j => f (x j)) le_rfl fun j =>
          Circuit.after (t := 0) hf (fun x : J → X => x j) (Circuit.entry Circuit.input j))
        fun i => ⟨⟨i.1.1, i.1.2, i.2⟩, fun _ => rfl⟩,
      Circuit.table _ le_rfl fun j => Circuit.after hg _ (rewire (Prod.mk j)),
      fun x h => funext fun j => back _ (h j)⟩

theorem pairs (L : ℕ) : Packs p (fun _ : Fin L → ZMod p × ZMod p => True) (2 * L) 0 := by
  refine (((vector (Fin L)).prod (vector (Fin L))).via 0 (fun β => (fun k => (β k).1, fun k => (β k).2)) (fun v k => (v.1 k, v.2 k))
    (Circuit.recode Circuit.input ?_) (Circuit.recode Circuit.input ?_) fun _ _ => ⟨⟨trivial, trivial⟩, rfl⟩).mono (by simp; omega) le_rfl
  · rintro (⟨k, i⟩ | ⟨k, i⟩)
    exacts [⟨⟨k, .inl i⟩, fun _ => rfl⟩, ⟨⟨k, .inr i⟩, fun _ => rfl⟩]
  · rintro ⟨k, i | i⟩
    exacts [⟨.inl ⟨k, i⟩, fun _ => rfl⟩, ⟨.inr ⟨k, i⟩, fun _ => rfl⟩]

end Packs

variable {I J : Type} [Coordinates I]

/-- The matrix that lists the first `k` entries at which `mark` is not zero. -/
def listing (k : ℕ) (mark : I → ZMod p) : Matrix (Fin k) I (ZMod p) :=
  of fun a i => if mark i ≠ 0 ∧ #{j | position j < position i ∧ mark j ≠ 0} = a.1 then 1 else 0

theorem listing_back {mark : I → ZMod p} (few : #{i | mark i ≠ 0} ≤ k) {A : Matrix I J (ZMod p)} (zero : ∀ i j, mark i = 0 → A i j = 0) :
    (listing k mark)ᵀ * (listing k mark * A) = A := by
  ext i j
  by_cases hi : mark i = 0
  · simp [Matrix.mul_apply, listing, hi, zero i j hi]
  have lt {i} (hi : mark i ≠ 0) (s : Finset I) (h : ∀ j, position j ≤ position i → mark j ≠ 0 → j ∈ s) :
      #{j | position j < position i ∧ mark j ≠ 0} < #s :=
    card_lt_card ⟨fun j hj => h j (mem_filter.1 hj).2.1.le (mem_filter.1 hj).2.2, fun sub => lt_irrefl _ (mem_filter.1 (sub (h i le_rfl hi))).2.1⟩
  have mono {i i'} (hi : mark i ≠ 0) (h : position i < position i') :=
    lt hi {j | position j < position (I := I) i' ∧ mark j ≠ 0} fun j le ne => mem_filter.2 ⟨mem_univ _, le.trans_lt h, ne⟩
  let a : Fin k := ⟨_, (lt hi _ (by simp +contextual)).trans_le few⟩
  have one : listing k mark a i = 1 := ite_eq_left ⟨hi, rfl⟩
  have others (i') (ne : i' ≠ i) : listing k mark a i' = 0 := ite_eq_right fun h =>
    (Coordinates.position_injective.ne ne).lt_or_gt.elim (fun less => (mono h.1 less).ne h.2) fun more => (mono hi more).ne' h.2
  rw [Matrix.mul_apply, Fintype.sum_eq_single a fun b ne => mul_eq_zero_of_left (ite_eq_right fun h => ne (Fin.ext h.2.symm)) _, Matrix.mul_apply,
    Fintype.sum_eq_single i fun i' ne => mul_eq_zero_of_left (others i' ne) _, transpose_apply, one, one_mul, one_mul]

theorem circuit_listing (size : Fintype.card I ≤ 11000) (few : k ≤ 11000) : HasCirc (fun mark : I → ZMod p => listing k mark) (2 ^ 61) := by
  circuit [listing]

/-- Of a matrix with few nonzero rows we write these rows, and where they stand. -/
theorem packs_rows [Fintype J] (size : Fintype.card I ≤ 11000) (few : k ≤ 11000) (width : Fintype.card J ≤ 2 ^ 18) :
    Packs p (fun A : I → J → ZMod p => ∃ s : Finset I, #s ≤ k ∧ ∀ i ∉ s, ∀ j, A i j = 0) (Fintype.card I + k * Fintype.card J) (2 ^ 62) := by
  classical
  have := circuit_listing (p := p) size few
  refine (((Packs.vector I).prod ((Packs.vector J).pi (Fin k))).via (2 ^ 62)
    (fun A => (fun i => if ∀ j, A i j = 0 then 0 else 1, fun a j => (listing k (fun i => if ∀ j, A i j = 0 then 0 else (1 : ZMod p)) * of A) a j))
    (fun y i j => ((listing k y.1)ᵀ * of y.2) i j) (by circuit) (by circuit) fun A ⟨s, small, zero⟩ => ⟨by simp, ?_⟩).mono (by simp) (by simp)
  refine listing_back (A := of A) ((card_le_card fun i hi => ?_).trans small) fun i j h => ?_
  · by_contra out; exact (mem_filter.1 hi).2 (ite_eq_left (zero i out))
  · exact (by simpa using h : ∀ j, A i j = 0) j

theorem card_nonpivots (C : Code p I) : #{i | echelon C i i = 0} = Fintype.card I - C.dim := by
  have sum := card_filter_add_card_filter_not (s := univ) fun k => echelon C k k = 0
  rw [card_pivots, card_univ] at sum
  omega

/-- Of a code we write the pivots, and the entries of the echelon basis in the other columns. -/
theorem packs_code (size : Fintype.card I ≤ 11000) (few : k ≤ 11000) :
    Packs p (fun C : Code p I => C.dim = k) (Fintype.card I + k * (Fintype.card I - k)) (2 ^ 63) := by
  obtain ⟨l, hl⟩ : ∃ l, l = Fintype.card I - k := ⟨_, rfl⟩
  have rest : l ≤ 11000 := by omega
  have := circuit_listing (p := p) size few
  have := circuit_listing (p := p) size rest
  refine (((Packs.vector I).prod ((Packs.vector (Fin l)).pi (Fin k))).via (2 ^ 63)
    (fun C : Code p I => (fun i => echelon C i i, fun a b => (listing k (fun i => echelon C i i) *
      (listing l (fun i => 1 - echelon C i i) * of fun j i : I => if i = j then 0 else echelon C i j : Matrix (Fin l) I (ZMod p))ᵀ :
        Matrix (Fin k) (Fin l) (ZMod p)) a b))
    (fun y => LinearCode.ofGenerator (of fun i j : I => if i = j then y.1 i else
      ((listing l fun i => 1 - y.1 i)ᵀ * ((listing k y.1)ᵀ * of y.2 : Matrix I (Fin l) (ZMod p))ᵀ : Matrix I I (ZMod p)) j i))
    (by circuit) (by circuit) fun C dim => ⟨by simp, ?_⟩).mono (by simp [hl]) (by simp)
  have E := isEchelon_echelon C
  have pivot (j) : 1 - echelon C j j ≠ 0 ↔ echelon C j j = 0 :=
    ⟨fun h => by_contra fun ne => h (by simp [E.column ne j]), fun h => by simp [h]⟩
  refine Eq.trans (congrArg _ (Matrix.ext fun i j => ?_)) (ofGenerator_echelon C)
  have eta (M : Matrix (Fin k) (Fin l) (ZMod p)) : (of fun a b => M a b) = M := rfl
  simp only [of_apply, eta]
  rw [listing_back ((card_pivots C).trans dim).le fun i b h => by simp [Matrix.mul_apply, E.row_eq_zero h], transpose_transpose,
    listing_back (by simp only [pivot, card_nonpivots, dim, hl, le_rfl]) fun j i h => by
      simp +contextual [E.column (mt (pivot j).2 (not_not.2 h)) i]]
  split_ifs with h <;> simp [h]

end EKEX.Size
