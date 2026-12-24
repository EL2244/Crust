import TestableCodes.TannerCode.Group

/-!
# The torus (Section 4.2)

Conjugation by a diagonal matrix is a symmetry of `G` that can multiply the lengths of the steps in one direction by any
nonzero factor. If `e` is a large prime, then the number of these symmetries has only large prime factors, and so they
fix every member of a short list.
-/

noncomputable section

namespace TestableCodes
open Finset Tanner.Twists.Periodic
open Tanner.Twists (Periodic)

/-- The **torus** `𝕋` of invertible periodic diagonal matrices. -/
abbrev Torus (F : Type) [Field F] := ZMod 3 → Fˣ

variable {F : Type} [Field F] {m n ν : ℕ}

/-! ## The action on the group -/

/-- The factor `α_{a, b} (τ)` by which conjugation multiplies the entry `(a, b)`. -/
def root (a b : ZMod 3) (τ : Torus F) : F := τ a / τ b

@[simp] theorem root_self (a : ZMod 3) (τ : Torus F) : root a a τ = 1 := div_self (τ a).ne_zero

theorem root_mul_root (a b c : ZMod 3) (τ : Torus F) : root a b τ * root b c τ = root a c τ :=
  div_mul_div_cancel₀ (τ b).ne_zero

/-- Off the diagonal, the factor can be anything but zero. -/
theorem exists_root_eq {a b : ZMod 3} (ne : a ≠ b) {c : F} (hc : c ≠ 0) : ∃ τ, root a b τ = c :=
  ⟨fun i => if i = a then .mk0 c hc else 1, by simp [root, ne.symm]⟩

/-- Conjugation of a periodic matrix by `τ`. -/
def conjugate (τ : Torus F) : Periodic F m →+* Periodic F m where
  toFun x := .of m fun a n => root a (a + n) τ * x.entry a n
  map_zero' := Periodic.ext fun a n hn => by simp [entry_of hn]
  map_add' x y := Periodic.ext fun a n hn => by simp [entry_of hn, mul_add]
  map_one' := Periodic.ext fun a n hn => by
    rw [entry_of hn, entry_one]
    split_ifs with h <;> simp [h]
  map_mul' x y := Periodic.ext fun a n hn => by
    rw [entry_of hn, entry_mul hn, entry_mul hn, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have le := mem_range_succ_iff.1 hi
    rw [entry_of (by omega), entry_of (by omega), mul_mul_mul_comm, root_mul_root, add_assoc, ← Nat.cast_add,
      Nat.add_sub_cancel' le]

theorem entry_conjugate (τ : Torus F) (x : Periodic F m) (a : ZMod 3) (n : ℕ) :
    (conjugate τ x).entry a n = root a (a + n) τ * x.entry a n := by
  obtain high | low := Nat.lt_or_ge m n
  · rw [entry_of_lt high, entry_of_lt high, mul_zero]
  · exact entry_of low _

theorem conjugate_single (τ : Torus F) (a : ZMod 3) (n : ℕ) (c : F) :
    conjugate τ (single m a n c) = single m a n (root a (a + n) τ * c) :=
  Periodic.ext fun b l hl => by
    rw [entry_conjugate, entry_single hl, entry_single hl]
    split_ifs with h
    exacts [by rw [h.1, h.2], mul_zero _]

theorem conjugate_mat_u (τ : Torus F) (i : ZMod 3) (x : F) :
    conjugate τ (mat (u i x : G F ν)) = mat (u i (root (i - 1) i τ * x) : G F ν) := by
  simp [mat_u, conjugate_single]

/-- Conjugation maps steps to steps, and so it preserves `G`. -/
theorem exists_mat_eq_conjugate (τ : Torus F) (g : G F ν) : ∃ g' : G F ν, mat g' = conjugate τ (mat g) := by
  induction g using G.induction with
  | one => exact ⟨1, by simp⟩
  | step g i x ih =>
    obtain ⟨g', hg'⟩ := ih
    exact ⟨g' * u i _, by rw [map_mul, map_mul, map_mul, hg', conjugate_mat_u]⟩

/-- We write `τ • g` for `τ g τ⁻¹`. -/
instance : SMul (Torus F) (G F ν) := ⟨fun τ g => (exists_mat_eq_conjugate τ g).choose⟩

theorem mat_smul (τ : Torus F) (g : G F ν) : mat (τ • g) = conjugate τ (mat g) :=
  (exists_mat_eq_conjugate τ g).choose_spec

instance : MulDistribMulAction (Torus F) (G F ν) where
  one_smul g := mat_injective <| Periodic.ext fun a n _ => by simp [mat_smul, entry_conjugate, root]
  mul_smul τ τ' g := mat_injective <| Periodic.ext fun a n _ => by
    simp only [mat_smul, entry_conjugate, root, Pi.mul_apply, Units.val_mul]
    ring
  smul_one τ := mat_injective (by simp [mat_smul])
  smul_mul τ g h := mat_injective (by simp [mat_smul])

/-- The torus scales the steps. -/
theorem smul_u (τ : Torus F) (i : ZMod 3) (x : F) : τ • (u i x : G F ν) = u i (root (i - 1) i τ * x) :=
  mat_injective (by rw [mat_smul, conjugate_mat_u])

/-- The torus acts linearly on `Hₖ`. -/
theorem smul_heis (τ : Torus F) (k : ZMod 3) : ∃ c : Fin 3 → F, ∀ x, τ • (heis k x : G F ν) = heis k (c * x) :=
  ⟨![root k (k + 1) τ, root (k + 1) (k + 1 + 1) τ, root k (k + 2) τ], fun x =>
    mat_injective (by simp [mat_smul, mat_heis, conjugate_single])⟩

/-! ## The torus cannot act on a small set -/

variable [Fintype F]

theorem Torus.card_eq : Nat.card (Torus F) = (Fintype.card F - 1) ^ 3 := by
  rw [Nat.card_fun, Nat.card_units, Nat.card_zmod, Nat.card_eq_fintype_card]

/-- If `e` is prime, then every prime factor `p` of `2 ^ e - 1` exceeds `e`, which is the order of `2` modulo `p`. -/
theorem lt_of_dvd_two_pow_sub_one {e p : ℕ} (he : e.Prime) (hp : p.Prime) (dvd : p ∣ 2 ^ e - 1) : e < p := by
  have := Fact.mk he
  have := Fact.mk hp
  have power : (2 : ZMod p) ^ e = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ p).2 dvd
    rwa [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at this
  have order : orderOf (2 : ZMod p) = e :=
    orderOf_eq_prime power fun two => one_ne_zero (α := ZMod p) (by linear_combination two)
  exact order ▸ ZMod.orderOf_lt hp.one_lt 2

variable [Alphabet F] (prime : (bits F).Prime)
include prime

/-- So the torus has no proper subgroup of index at most `e`. -/
theorem Torus.eq_top_of_index_le {H : Subgroup (Torus F)} (small : H.index ≤ bits F) : H = ⊤ := by
  rw [← Subgroup.index_eq_one]
  by_contra proper
  obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd proper
  have order : p ∣ (2 ^ bits F - 1) ^ 3 := by
    rw [← Alphabet.card_eq, ← Torus.card_eq]
    exact dvd.trans H.index_dvd_card
  have large : bits F < p := lt_of_dvd_two_pow_sub_one prime hp (hp.dvd_of_dvd_pow order)
  have le : p ≤ H.index := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos H.index_dvd_card Nat.card_pos) dvd
  omega

/-- **Equation (4.1).** The torus fixes a point whose orbit has at most `e` elements. -/
theorem Torus.smul_eq_self {α : Type} [MulAction (Torus F) α] {a : α}
    (small : (MulAction.orbit (Torus F) a).ncard ≤ bits F) (τ : Torus F) : τ • a = a := by
  rw [← MulAction.mem_stabilizer_iff, eq_top_of_index_le prime ((MulAction.index_stabilizer _ a).trans_le small)]
  trivial

/-- In particular it has no nontrivial homomorphism to a small group. -/
theorem Torus.map_eq_one {Γ : Type} [Group Γ] [Finite Γ] (small : Nat.card Γ ≤ bits F) (f : Torus F →* Γ)
    (τ : Torus F) : f τ = 1 := by
  rw [← f.mem_ker, eq_top_of_index_le prime ((Subgroup.index_ker f).trans_le (f.range.card_le_card_group.trans small))]
  trivial

end TestableCodes
