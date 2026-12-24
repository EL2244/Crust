import QuantumMerkle.Time.Join
import Shared.Complexity.PolyTime.Search.Field

/-!
# Finding the field

The parties need an irreducible polynomial of degree `ℓ` over `F₂`, which the paper takes for granted. They can afford the
sieve of Eratosthenes: there are `ℓ 2 ^ ℓ` products to cross out, and the first polynomial that remains is irreducible.
A monic polynomial is given by the number whose binary digits are its lower coefficients.
-/

noncomputable section
namespace QuantumMerkle.Time
open Complexity Complexity.WordRAM Polynomial
variable {ℓ : ℕ}

/-- The monic polynomial of degree `n` whose lower coefficients are the binary digits of `c`. -/
def monicOf (n c : ℕ) : F2[X] := monicWith (bin n c)

theorem natDegree_monicOf (n c : ℕ) : (monicOf n c).natDegree = n := natDegree_eq_of_degree_eq_some (degree_monicWith _)

theorem coeff_monicOf (n c i : ℕ) :
    (monicOf n c).coeff i = (if i = n then 1 else 0) + if i < n then binDigit c i else 0 := by
  rw [monicOf, monicWith, coeff_add, coeff_X_pow]
  simp only [bin]
  rw [Fin.sum_univ_eq_sum_range fun j => C (binDigit c j) * X ^ j]
  simp [finsetSum_coeff, coeff_X_pow]

/-- The number of a monic polynomial of degree `n`. -/
def numberOf (n : ℕ) (f : F2[X]) : ℕ := num fun i : Fin n => f.coeff i

theorem monicOf_numberOf {f : F2[X]} {n : ℕ} (monic : f.Monic) (degree : f.natDegree = n) :
    monicOf n (numberOf n f) = f := by
  rw [monicOf, numberOf, bin_num, monicWith_coeff monic degree]

/-- The digits of `c` below and above position `n` give two factors, of the degrees `n` and `ℓ - n`. -/
def product (ℓ n c : ℕ) : F2[X] := monicOf n c * monicOf (ℓ - n) (c >>> n)

/-- The numbers of all products of two nonconstant factors. -/
def crossedOut (ℓ : ℕ) : List ℕ :=
  List.ofFn fun i : Fin ((ℓ - 1) * 2 ^ ℓ) => numberOf ℓ (product ℓ (i.divNat + 1) i.modNat)

/-- Any two monic factors occur in the sieve. -/
theorem exists_product_eq {f g : F2[X]} (hf : f.Monic) (hg : g.Monic) (degree : f.natDegree + g.natDegree = ℓ) :
    ∃ c < 2 ^ ℓ, product ℓ f.natDegree c = f * g := by
  subst degree
  have low : numberOf f.natDegree f < 2 ^ f.natDegree := num_lt _
  have high : numberOf g.natDegree g < 2 ^ g.natDegree := num_lt _
  refine ⟨numberOf f.natDegree f + 2 ^ f.natDegree * numberOf g.natDegree g, ?_, ?_⟩
  · have := Nat.mul_le_mul_left (2 ^ f.natDegree) (Nat.add_one_le_of_lt high)
    rw [pow_add]
    linarith
  rw [product, Nat.add_sub_cancel_left, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt low, Nat.zero_add, monicOf_numberOf hg rfl, monicOf, ← bin_mod, Nat.add_mul_mod_self_left, bin_mod,
    ← monicOf, monicOf_numberOf hf rfl]

/-- The sieve leaves exactly the irreducible polynomials. -/
theorem irreducible_monicOf_iff (pos : 0 < ℓ) {c : ℕ} (lt : c < 2 ^ ℓ) : Irreducible (monicOf ℓ c) ↔ c ∉ crossedOut ℓ := by
  have monic (n c : ℕ) : (monicOf n c).Monic := monic_monicWith _
  rw [(monic ℓ c).irreducible_iff_natDegree, crossedOut, List.mem_ofFn]
  constructor
  · rintro ⟨-, irreducible⟩ ⟨i, rfl⟩
    have := i.divNat.2
    have := irreducible _ _ (monic (i.divNat + 1) i.modNat) (monic (ℓ - (i.divNat + 1)) _)
      (monicOf_numberOf ((monic ..).mul (monic ..)) (by
        rw [(monic ..).natDegree_mul (monic ..), natDegree_monicOf, natDegree_monicOf]; omega)).symm
    simp only [natDegree_monicOf] at this
    omega
  refine fun remains => ⟨fun one => pos.ne' (by simpa [natDegree_monicOf] using congrArg natDegree one), ?_⟩
  intro f g hf hg eq
  have degree : f.natDegree + g.natDegree = ℓ := by rw [← hf.natDegree_mul hg, eq, natDegree_monicOf]
  obtain ⟨e, small, found⟩ := exists_product_eq hf hg degree
  by_contra nonconstant
  refine remains ⟨Fin.mkDivMod ⟨f.natDegree - 1, by omega⟩ ⟨e, small⟩, ?_⟩
  rw [Fin.divNat_mkDivMod, Fin.modNat_mkDivMod, Nat.sub_add_cancel (by omega), found, eq, numberOf]
  exact (congrArg num (funext fun i => by simp [coeff_monicOf, i.2.ne, bin])).trans (num_bin lt)

/-- The first irreducible polynomial of degree `ℓ`. -/
def modulus (ℓ : ℕ) : ℕ := ((List.finRange (2 ^ ℓ)).find? (·.val ∉ crossedOut ℓ)).elim 0 Fin.val

theorem modulus_spec (pos : 0 < ℓ) : modulus ℓ < 2 ^ ℓ ∧ Irreducible (monicOf ℓ (modulus ℓ)) := by
  unfold modulus
  cases found : (List.finRange (2 ^ ℓ)).find? (·.val ∉ crossedOut ℓ) with
  | none =>
    obtain ⟨f, monic, irreducible, degree⟩ := FiniteField.exists_irreducible (K := F2) pos.ne'
    rw [← monicOf_numberOf monic degree] at irreducible
    exact absurd (decide_eq_true ((irreducible_monicOf_iff pos (num_lt _)).1 irreducible))
      (List.find?_eq_none.1 found ⟨numberOf ℓ f, num_lt _⟩ (List.mem_finRange _))
  | some c => exact ⟨c.2, (irreducible_monicOf_iff pos c.2).2 (by simpa using List.find?_some found)⟩

/-! ## The time of the sieve -/

variable {Γ : Type} [Stored Γ] {ℓ n c i : Γ → ℕ}

theorem quick_coeff_product (hℓ : Quick ℓ) (hn : Quick n) (hc : Quick c) (hi : Few i) :
    Quick fun a => (product (ℓ a) (n a) (c a)).coeff (i a) := by
  have := hi.quick
  refine ((hi.add (.const 1)).parity
    (f := fun a j => (monicOf (n a) (c a)).coeff j * (monicOf (ℓ a - n a) (c a >>> n a)).coeff (i a - j))
    (by simp only [coeff_monicOf]; fast)).congr fun a => ?_
  rw [product, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]

/-- The field is found in time about `m = 2 ^ ℓ`. -/
theorem fast_modulus (hm : Quick fun a => 2 ^ ℓ a) : Fast (fun a => 2 ^ ℓ a) fun a => modulus (ℓ a) := by
  have hℓ := Few.of_two_pow hm
  have size : Quick fun a => (ℓ a - 1) * 2 ^ ℓ a := (hℓ.quick.subNat (.const 1)).mulNat hm
  have products : Fast (fun a => (ℓ a - 1) * 2 ^ ℓ a) fun a => crossedOut (ℓ a) :=
    fast_ofFn size (quick_num hm.weaken (quick_coeff_product hℓ.quick.weaken.weaken
      ((Fast.var.finVal.divNat hm.weaken).addNat (.const 1)).weaken (Fast.var.finVal.modNat hm.weaken).weaken
      (hℓ.weaken.weaken.of_le Fast.var.finVal fun z => z.2.2.le)))
  have marks := (fast_buckets (key := fun _ c => c) products Fast.var fun _ => List.length_ofFn.le).within
    (T := fun a => 2 ^ ℓ a) ((hℓ.within_mul .self).mono fun a => (mul_comm ..).trans_le (Nat.mul_le_mul_left _ (by omega)))
  refine (marks.bind (fun a marks => ((List.finRange (2 ^ ℓ a)).find? fun c => (marks c.val).1 = 0).elim 0 Fin.val)
    ?_).congr fun a => by simp [modulus, buckets, List.forall_mem_ne']
  exact ((fast_finRange hm.weaken).find? (by fast) (by simp)).optionElim (.const 0) Fast.var.finVal

end QuantumMerkle.Time
