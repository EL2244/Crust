import SumsOfProducts.Degrees.Spaces

/-!
# The Dedekind–Mertens lemma, and links (Lemmas 13.1 and 13.2)

The convolution of two vectors has only linearly many entries. Yet within a polynomial of large degree in the first
vector, it is as good as the list of all products of an entry of each. A *link* of `α` and `γ` is the convolution of the
`ρ`-th powers of `α` with `γ`. It can replace `γ`, and each such replacement lowers the degree in `α` by `ρ`.

The exponent in the Dedekind–Mertens lemma is here the length of the second vector, which is one more than in the
paper. The induction then starts from empty vectors.
-/

noncomputable section

namespace SumsOfProducts.Degrees

open Submodule (span)

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {p q l : ℕ} {a b : ℕ → R}

/-! ## Spans and convolutions -/

variable (k) in
/-- The span of the first `p` entries of `a`. -/
def lin (p : ℕ) (a : ℕ → R) : Submodule k R := ∑ i ∈ Finset.range p, span k {a i}

theorem lin_zero : lin k 0 a = 0 := Finset.sum_range_zero _

theorem lin_succ : lin k (p + 1) a = lin k p a + span k {a p} := Finset.sum_range_succ _ _

theorem lin_le {H : Submodule k R} : lin k p a ≤ H ↔ ∀ i < p, a i ∈ H := by
  simp only [lin, Submodule.sum_le_iff, Finset.mem_range, Submodule.span_singleton_le_iff_mem]

/-- The convolution of the first `p` entries of `a` with the first `q` entries of `b`. -/
def convolution (p q : ℕ) (a b : ℕ → R) (l : ℕ) : R :=
  ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q, if i + j = l then a i * b j else 0

theorem convolution_comm : convolution p q a b = convolution q p b a := funext fun l => by
  rw [convolution, convolution, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [add_comm, mul_comm]

theorem convolution_mem {H : Submodule k R} (h : ∀ i < p, ∀ j < q, i + j = l → a i * b j ∈ H) :
    convolution p q a b l ∈ H :=
  H.sum_mem fun i hi => H.sum_mem fun j hj => by
    split_ifs with e
    exacts [h i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) e, H.zero_mem]

theorem convolution_last : convolution (p + 1) (q + 1) a b (p + q) = a p * b q := by
  rw [convolution, Finset.sum_eq_single_of_mem p (by simp)]
  · simp
  · refine fun i hi ne => Finset.sum_eq_zero fun j hj => ite_eq_right ?_
    rw [Finset.mem_range] at hi hj
    omega

/-- Dropping the last entry of `a` changes the convolution by multiples of that entry. -/
theorem span_convolution_le : span k (Set.range (convolution p q a b)) ≤
    span k (Set.range (convolution (p + 1) q a b)) + span k {a p} * lin k q b := by
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun l => ?_)
  have split : convolution p q a b l =
      convolution (p + 1) q a b l - ∑ j ∈ Finset.range q, if p + j = l then a p * b j else 0 := by
    rw [convolution, convolution, Finset.sum_range_succ, add_sub_cancel_right]
  rw [split]
  refine Submodule.sub_mem_sup (Submodule.subset_span ⟨l, rfl⟩) (Submodule.sum_mem _ fun j hj => ?_)
  split_ifs
  · exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (lin_le.1 le_rfl j (Finset.mem_range.1 hj))
  · exact Submodule.zero_mem _

/-! ## Dedekind–Mertens -/

/-- The step of the induction. The spaces `x` and `y` are spanned by the last entries of the two vectors. -/
theorem dedekind_mertens_step {A A' B B' C x y : Submodule k R} (hA : A = A' + x) (hB : B = B' + y) (top : x * y ≤ C)
    (without_y : A ^ (q + 1) * B' ≤ A ^ q * (C + y * A))
    (without_x : A' ^ (q + 2) * B ≤ A ^ (q + 1) * (C + x * B)) : A ^ (q + 2) * B ≤ A ^ (q + 1) * C := by
  have last : x ≤ A := le_add_self.trans hA.ge
  have with_x : A ^ (q + 1) * (x * B) ≤ A ^ (q + 1) * C :=
    calc A ^ (q + 1) * (x * B) = x * (A ^ (q + 1) * B') + A ^ (q + 1) * (x * y) := by rw [hB]; ring
      _ ≤ x * (A ^ q * (C + y * A)) + A ^ (q + 1) * (x * y) := add_le_add (mul_le_mul_right without_y x) le_rfl
      _ = A ^ q * x * C + A ^ (q + 1) * (x * y + x * y) := by ring
      _ ≤ A ^ (q + 1) * C := add_le (mul_le_mul_left ((mul_le_mul_right last _).trans (pow_succ A q).ge) C)
          (mul_le_mul_right (add_le top top) _)
  rw [show A ^ (q + 2) * B = B * (A' + x) ^ (q + 2) by rw [hA, mul_comm]]
  refine mul_add_pow_le fun i j e => ?_
  obtain _ | j := j
  · obtain rfl : i = q + 2 := e
    refine le_of_eq_of_le (by rw [pow_zero, mul_one, mul_comm]) (without_x.trans ?_)
    rw [mul_add]
    exact add_le le_rfl with_x
  · calc B * A' ^ i * x ^ (j + 1) = A' ^ i * x ^ j * (x * B) := by ring
      _ ≤ A ^ i * A ^ j * (x * B) := mul_le_mul_left (mul_le_mul'
          (pow_le_pow_left' (le_self_add.trans hA.ge) i) (pow_le_pow_left' last j)) _
      _ ≤ A ^ (q + 1) * C := by rwa [← pow_add, show i + j = q + 1 by omega]

/-- **Lemma 13.1** (Dedekind–Mertens). -/
theorem dedekind_mertens (p q : ℕ) (a b : ℕ → R) :
    lin k p a ^ (q + 1) * lin k q b ≤ lin k p a ^ q * span k (Set.range (convolution p q a b)) := by
  induction q generalizing p with
  | zero => rw [lin_zero, mul_zero, Submodule.zero_eq_bot]; exact bot_le
  | succ q shorter_b =>
    induction p with
    | zero => rw [lin_zero, pow_succ, mul_zero, zero_mul, Submodule.zero_eq_bot]; exact bot_le
    | succ p shorter_a =>
      refine dedekind_mertens_step lin_succ lin_succ ?_ ((shorter_b _).trans (mul_le_mul_right ?_ _))
        (shorter_a.trans (mul_le_mul' (pow_le_pow_left' (le_self_add.trans lin_succ.ge) _) span_convolution_le))
      · refine Submodule.span_mul_span_le.2 fun x hx y hy => Submodule.subset_span ⟨p + q, ?_⟩
        rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy, convolution_last]
      · rw [convolution_comm (a := a), convolution_comm (a := a)]
        exact span_convolution_le

/-! ## Links -/

/-- In a long enough product of entries, some entry occurs `ρ` times. -/
theorem lin_pow_le {ρ : ℕ} (hρ : 0 < ρ) (p : ℕ) (a : ℕ → R) :
    lin k p a ^ (ρ * p + ρ) ≤ lin k p a ^ (ρ * p) * lin k p fun i => a i ^ ρ := by
  induction p with
  | zero => rw [lin_zero, zero_pow (by omega), Submodule.zero_eq_bot]; exact bot_le
  | succ p ih =>
    have power : span k {a p} ^ ρ = span k {a p ^ ρ} := by rw [Submodule.span_pow, Set.singleton_pow]
    rw [lin_succ, lin_succ, ← power, Nat.mul_succ]
    generalize lin k p a = A, (lin k p fun i => a i ^ ρ) = A', span k {a p} = x, ρ * p = n at ih ⊢
    obtain ⟨S, hS⟩ : ∃ S, A + x = S := ⟨_, rfl⟩
    have mixed (i j : ℕ) : A ^ i * x ^ j ≤ S ^ (i + j) := by
      rw [pow_add, ← hS]
      exact mul_le_mul' (pow_le_pow_left' le_self_add i) (pow_le_pow_left' le_add_self j)
    refine (one_mul _).ge.trans (mul_add_pow_le fun i j e => ?_)
    rw [hS]
    obtain h | h := le_total ρ j
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show n + ρ = i + j by omega]
      exact le_of_eq_of_le (by ring) (mul_le_mul' (mixed i j) (le_add_left (le_refl (x ^ ρ))))
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show n + ρ ≤ i by omega)
      have first : A ^ n ≤ S ^ n := by simpa only [pow_zero, mul_one, Nat.add_zero] using mixed n 0
      calc 1 * A ^ (n + ρ + i) * x ^ j = A ^ (n + ρ) * (A ^ i * x ^ j) := by ring
        _ ≤ S ^ n * A' * S ^ (i + j) := mul_le_mul' (ih.trans (mul_le_mul_left first _)) (mixed i j)
        _ = S ^ (n + ρ) * A' := by rw [show i + j = ρ by omega]; ring
        _ ≤ _ := mul_le_mul_right le_self_add _

variable {V n ρ : ℕ}

/-- A vector followed by ones. -/
def padded (v : Fin n → R) (i : ℕ) : R := if h : i < n then v ⟨i, h⟩ else 1

theorem padded_val (v : Fin n → R) (i : Fin n) : padded v i = v i := dite_eq_left i.2

theorem padded_mem (v : Fin n → R) (i : ℕ) : padded v i ∈ aff k v := by
  unfold padded
  split_ifs
  exacts [mem_aff v _, one_mem_aff]

theorem lin_padded (v : Fin n → R) : lin k (n + 1) (padded v) = aff k v := by
  have entries := lin_le.1 (le_refl (lin k (n + 1) (padded v)))
  refine le_antisymm (lin_le.2 fun i _ => padded_mem v i) (aff_le (Submodule.one_le.2 ?_) fun i => ?_)
  · have last : padded v n = 1 := dite_eq_right (lt_irrefl n)
    exact last ▸ entries n n.lt_succ_self
  · exact padded_val v i ▸ entries i (by omega)

/-- The link `λ_ρ(α, γ)`. Only its first `V + n + 1` entries can differ from zero. -/
def link (ρ : ℕ) (α : Fin V → R) (γ : Fin n → R) : ℕ → R :=
  convolution (V + 1) (n + 1) (fun i => padded α i ^ ρ) (padded γ)

theorem link_mem (α : Fin V → R) (γ : Fin n → R) : link ρ α γ l ∈ aff k α ^ ρ * aff k γ :=
  convolution_mem fun i _ j _ _ => Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (padded_mem α i) ρ) (padded_mem γ j)

/-- **Lemma 13.2.** The link replaces `i` factors from `γ`, and lowers the degree in `α` by `ρ i`. -/
theorem replace_by_link {α : Fin V → R} {γ : Fin n → R} {Λ : Submodule k R} {e : ℕ} (hρ : 0 < ρ)
    (large : ρ * (V + n + 2) ≤ e) (hΛ : ∀ l < V + n + 1, link ρ α γ l ∈ Λ) (i : ℕ) :
    aff k α ^ (e + ρ * i) * aff k γ ^ i ≤ aff k α ^ e * Λ ^ i := by
  have repeated := lin_pow_le (k := k) hρ (V + 1) (padded α)
  have replaced := dedekind_mertens (k := k) (V + 1) (n + 1) (fun i => padded α i ^ ρ) (padded γ)
  have powers : (lin k (V + 1) fun i => padded α i ^ ρ) ≤ aff k α ^ ρ :=
    lin_le.2 fun i _ => Submodule.pow_mem_pow _ (padded_mem α i) ρ
  have entries : span k (Set.range (link ρ α γ)) ≤ Λ := Submodule.span_le.2 <| Set.range_subset_iff.2 fun l =>
    if h : l < V + n + 1 then hΛ l h else convolution_mem (H := Λ) fun _ _ _ _ _ => by omega
  replace replaced := replaced.trans (mul_le_mul_right entries _)
  rw [lin_padded, pow_add] at repeated
  rw [lin_padded, pow_succ _ (n + 1), mul_assoc] at replaced
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le large
  generalize (lin k (V + 1) fun i => padded α i ^ ρ) = A, aff k α = 𝔞, aff k γ = 𝔤 at repeated replaced powers ⊢
  calc 𝔞 ^ (ρ * (V + n + 2) + e + ρ * i) * 𝔤 ^ i
      = 𝔞 ^ e * 𝔤 ^ i * (𝔞 ^ (ρ * (V + 1)) * (𝔞 ^ ρ) ^ (n + 1 + i)) := by ring
    _ ≤ 𝔞 ^ e * 𝔤 ^ i * (𝔞 ^ (ρ * (V + 1)) * A ^ (n + 1 + i)) := mul_le_mul_right (mul_pow_le_mul_pow repeated _) _
    _ = 𝔞 ^ (e + ρ * (V + 1)) * (A ^ (n + 1) * (A * 𝔤) ^ i) := by ring
    _ ≤ 𝔞 ^ (e + ρ * (V + 1)) * ((𝔞 ^ ρ) ^ (n + 1) * Λ ^ i) :=
      mul_le_mul_right ((mul_pow_le_mul_pow replaced i).trans (mul_le_mul_left (pow_le_pow_left' powers _) _)) _
    _ = 𝔞 ^ (ρ * (V + n + 2) + e) * Λ ^ i := by ring

end SumsOfProducts.Degrees
