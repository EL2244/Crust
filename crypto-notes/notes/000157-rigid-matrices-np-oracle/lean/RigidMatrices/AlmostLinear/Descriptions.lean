import RigidMatrices.AlmostLinear.Residues
import RigidMatrices.Checking.Data
import RigidMatrices.Decomposition.Counting

/-!
# Descriptions of integer matrices

The verifier of the second theorem works at the rank `r = N / K`, where `N = 2 ^ ν` and `K` is about `2 ^ (4 √ν)`, and
at the sparsity `s = √r`. A *description* is a decomposition with these parameters whose entries are numbers below `p`.
We read it over the integers, where it agrees with the decomposed matrix only modulo `p`.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

/-! ## The parameters -/

/-- The logarithm of `K`. The second bound matters only for small `ν`, and spares us from excluding them. -/
def logRatio (ν : ℕ) : ℕ := min (4 * (ν.sqrt + 1)) ((ν + 2) / 3)

/-- The logarithm of the rank `r = N / K`. -/
def logRank (ν : ℕ) : ℕ := ν - logRatio ν

/-- The logarithm of the sparsity `s = √r`. -/
def logSparsity (ν : ℕ) : ℕ := logRank ν / 2

/-- `K r = N` and `s² ≤ r`. All bounds on the cost of the verifier come from these two facts. -/
theorem parameters (ν : ℕ) : logRatio ν + logRank ν = ν ∧ 2 * logSparsity ν ≤ logRank ν := by
  unfold logSparsity logRank logRatio
  omega

/-- The same, for all inputs of a verifier. -/
theorem parameters_on (Γ : Type) [Context Γ] (γ : Γ) :
    logRatio (logOrder γ) + logRank (logOrder γ) = logOrder γ ∧ 2 * logSparsity (logOrder γ) ≤ logRank (logOrder γ) :=
  parameters _

/-- An `N × r` matrix. -/
abbrev Thin (ν : ℕ) (R : Type) : Type := Matrix (Fin (2 ^ ν)) (Fin (2 ^ logRank ν)) R

/-! ## Descriptions -/

variable {p ν w : ℕ}

/-- An `N × w` matrix that is given by a list of `s` entries for each row. -/
structure Listing (p ν w : ℕ) where
  column : Fin (2 ^ ν) → Fin (2 ^ logSparsity ν) → Fin w
  entry : Fin (2 ^ ν) → Fin (2 ^ logSparsity ν) → Fin p

/-- The matrix that is listed. Entries in the same position add up. -/
def Listing.value (S : Listing p ν w) : Matrix (Fin (2 ^ ν)) (Fin w) ℕ :=
  .of fun u v => ∑ i, if S.column u i = v then (S.entry u i).val else 0

/-- A sparse part and two thin factors. -/
structure Description (p ν : ℕ) where
  sparse : Listing p ν (2 ^ ν)
  (left right : Thin ν (Fin p))

/-- The matrix that a description represents. -/
def Description.value (F : Description p ν) : Square (2 ^ ν) ℕ := F.sparse.value + naturals F.left * (naturals F.right)ᵀ

instance : Data (Listing p ν w) := .comap fun S => (S.column, S.entry)

instance : Data (Description p ν) := .comap fun F => (F.sparse, F.left, F.right)

/-- A sparse matrix has a listing modulo `p`. -/
theorem exists_listing [NeZero p] [NeZero w] {S : Matrix (Fin (2 ^ ν)) (Fin w) (ZMod p)}
    (sparse : RowSparse (2 ^ logSparsity ν) S) : ∃ L : Listing p ν w, residues p L.value = S := by
  choose support few zero using sparse
  choose list entries using fun u => exists_list_of_support (S u) (support u) (few u) (zero u)
  refine ⟨⟨fun u i => (list u i).1, fun u i => ⟨(list u i).2.val, ZMod.val_lt _⟩⟩, Matrix.ext fun u v => ?_⟩
  rw [entries, residues, map_apply, Listing.value, of_apply, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases here : (list u i).1 = v <;> simp [here]

/-- A matrix with a decomposition has a description modulo `p`. -/
theorem exists_description [Fact p.Prime] {M : Square (2 ^ ν) (ZMod p)}
    (h : Decomposable (2 ^ logRank ν) (2 ^ logSparsity ν) M) : ∃ F : Description p ν, residues p F.value = M := by
  obtain ⟨S, A, B, sparse, rfl⟩ := Decomposable.iff_factors.1 h
  obtain ⟨S, rfl⟩ := exists_listing sparse.rows
  obtain ⟨A, rfl⟩ := exists_naturals A
  obtain ⟨B', same⟩ := exists_naturals Bᵀ
  have right : residues p (naturals B')ᵀ = B := congrArg transpose same
  exact ⟨⟨S, A, B'⟩, by rw [Description.value, residues_add, residues_mul, right]⟩

/-- The entries of a described matrix are `O(N)`. -/
theorem Description.value_lt (F : Description p ν) (u v) : F.value u v < 2 ^ (ν + 2 * p + 1) := by
  have total {e} (le : e ≤ ν) (f : Fin (2 ^ e) → ℕ) (h : ∀ i, f i ≤ p * p) : ∑ i, f i < 2 ^ (ν + 2 * p) :=
    calc ∑ i, f i ≤ 2 ^ e * (p * p) := (sum_le_sum fun i _ => h i).trans (by simp)
      _ < 2 ^ ν * (2 ^ p * 2 ^ p) := Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right Nat.two_pos le)
        (Nat.mul_self_lt_mul_self Nat.lt_two_pow_self) (Nat.two_pow_pos ν)
      _ = _ := by ring
  have := parameters ν
  refine (Nat.add_lt_add (total (by omega) _ fun i => ?_) (total (by omega) _ fun i => ?_)).trans_eq (by omega)
  · split_ifs
    exacts [(Fin.is_lt _).le.trans p.le_mul_self, Nat.zero_le _]
  · exact Nat.mul_le_mul (F.left u i).2.le (F.right v i).2.le

/-! ## Descriptions that the verifier knows -/

variable (p) in
/-- The matrix with a one at `(u, π u)` for each row `u` that is kept. With `ones`, the matrix of all ones is added. -/
def Description.simple [NeZero p] (π : Fin (2 ^ ν) → Fin (2 ^ ν)) (kept : Fin (2 ^ ν) → Bool) (ones : Bool) :
    Description p ν where
  sparse := ⟨fun u _ => π u, fun u i => .ofNat p (if i = 0 then (kept u).toNat else 0)⟩
  left := .of fun _ i => .ofNat p (if i = 0 then ones.toNat else 0)
  right := .of fun _ _ => .ofNat p 1

theorem Description.value_simple [Fact p.Prime] (π : Fin (2 ^ ν) → Fin (2 ^ ν)) (kept ones u v) :
    (simple p π kept ones).value u v = (if π u = v then (kept u).toNat else 0) + ones.toNat := by
  have one_lt : 1 < p := Nat.Prime.one_lt Fact.out
  have bit (b : Bool) : b.toNat % p = b.toNat := Nat.mod_eq_of_lt (b.toNat_le.trans_lt one_lt)
  rw [value, Matrix.add_apply, Listing.value, of_apply, Matrix.mul_apply,
    Fintype.sum_eq_single 0 fun i ne => by simp [simple, ne],
    Fintype.sum_eq_single 0 fun i ne => by simp [simple, naturals, ne]]
  exact congrArg₂ _ (if_congr .rfl (by simp [simple, bit]) rfl)
    (by simp [simple, naturals, bit, Nat.mod_eq_of_lt one_lt])

/-- A listing of the identity matrix. -/
def Listing.identity (p ν : ℕ) [NeZero p] : Listing p ν (2 ^ ν) :=
  ⟨fun u _ => u, fun _ i => .ofNat p (if i = 0 then 1 else 0)⟩

theorem Listing.value_identity [Fact p.Prime] : (identity p ν).value = 1 := by
  ext u v
  rw [value, of_apply, Matrix.one_apply, Fintype.sum_eq_single 0 fun i ne => by simp [identity, ne]]
  exact if_congr .rfl (by simp [identity, Nat.mod_eq_of_lt (Nat.Prime.one_lt (p := p) Fact.out)]) rfl

end RigidMatrices.AlmostLinear
