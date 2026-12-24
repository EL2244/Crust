import WhiteBox.Lattice.Cipher

/-!
# The compiler of Section 9.2

It picks a secret vector `z` and adds masks to the tables. At addresses that encode a vector `u`, the masks of a pass add up
to `± (⟨z, u⟩ + e₀)`. It publishes the masked tables and `p = z A + e`. The program knows an `r` with `u = A r`, so it can
nearly remove the masks with `⟨p, r⟩`.
-/

noncomputable section
namespace WhiteBox.Lattice
open Complexity Cryptography Finset

variable {σ : Sizes} {R : Type} [CommRing R]

/-! ## The masks -/

/-- The two passes use opposite signs. -/
def sign (h : Fin 2) : R := if h = 0 then 1 else -1

theorem sign_zero : (sign 0 : R) = 1 := rfl

theorem sign_one : (sign 1 : R) = -1 := rfl

theorem sign_mul_sign (h : Fin 2) : (sign h * sign h : R) = 1 := by unfold sign; split_ifs <;> simp

/-- The array `x`, with its first member changed to give the sum `total`. For uniform `x`, the result is uniform subject to
that sum. -/
def withSum (total : R) (x : Spot σ → R) (s : Spot σ) : R := x s + if s = (0, 0, 0) then total - ∑ s, x s else 0

theorem sum_withSum (total : R) (x : Spot σ → R) : ∑ s, withSum total x s = total := by
  simp only [withSum, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, add_sub_cancel]

theorem withSum_add (total : R) (x δ : Spot σ → R) (s : Spot σ) :
    withSum (∑ s, δ s + total) (x + δ) s = withSum total x s + δ s := by
  simp only [withSum, Pi.add_apply, sum_add_distrib]
  split_ifs <;> ring

/-- The coefficient of the address bit `s` in `⟨z, w' - w⟩`. -/
def slope (z : Fin σ.d → ZMod σ.Q) : Residues σ (Spot σ) := fun h s => -sign s.1 * (2 ^ s.2.2.val : ℕ) * reduce h (z s.2.1)

/-- The two masks of each table. They differ by the slope, and the masks at the address 0 add up to `± e₀`. -/
def masks (z : Fin σ.d → ZMod σ.Q) (e₀ : ZMod σ.Q) (x : Residues σ (Spot σ)) : Residues σ (Spot σ × F2) :=
  fun h (s, c) => sign h * (withSum (reduce h e₀) (x h) s + c.val * slope z h s)

theorem sum_slope (z u : Fin σ.d → ZMod σ.Q) (w : Residues σ (Fin σ.d)) (h : Fin 2) :
    ∑ s, (address u (toWords w) h s).val * slope z h s = reduce h (u ⬝ᵥ z) := by
  have word (half : Fin 2) (j : Fin σ.d) (x : ZMod (σ.q h)) :
      ∑ i, (toWord σ.b x i).val * slope z h (half, j, i) = x * (-sign half * reduce h (z j)) := by
    conv_rhs => rw [← residue_toWord (σ.q_le h) x, residue, num, Nat.cast_sum, sum_mul]
    exact sum_congr rfl fun i _ => by rw [slope, Nat.cast_mul]; ring
  simp only [address_toWords, Fintype.sum_prod_type, word, Fin.sum_univ_two, ← sum_add_distrib, dotProduct, map_sum, map_mul]
  exact sum_congr rfl fun j _ => by simp [sign, add_mul]

/-- **Equation (9.1).** At addresses that encode `u`, the masks of a pass add up to `± (⟨z, u⟩ + e₀)`. -/
theorem sum_masks (z u : Fin σ.d → ZMod σ.Q) (e₀ : ZMod σ.Q) (x : Residues σ (Spot σ)) (w : Residues σ (Fin σ.d)) (h) :
    ∑ s, masks z e₀ x h (s, address u (toWords w) h s) = sign h * reduce h (u ⬝ᵥ z + e₀) := by
  simp only [masks, ← mul_sum, sum_add_distrib, sum_withSum, sum_slope, map_add, add_comm]

/-! ## The public string -/

/-- The entries of a key, arranged by pass, table and address. -/
def keyWords : Key σ.params ≃ Words σ (Spot σ × F2) where
  toFun k h i := k.1 (table (h, i.1)) fun _ => i.2
  invFun x := (fun ℓ c => x (table.symm ℓ).1 ((table.symm ℓ).2, c 0), 0)
  left_inv k := Prod.ext (funext₂ fun ℓ c => by
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    exact congrArg (k.1 ℓ) (funext fun i => congrArg c (Subsingleton.elim (α := Fin 1) ..))) (funext fun i => i.elim0)
  right_inv x := by simp only [Equiv.symm_apply_apply]

/-- The key whose entries are the given residues. -/
def keyOf (T : Residues σ (Spot σ × F2)) : Key σ.params := keyWords.symm (toWords T)

@[simp] theorem keyWords_keyOf (T : Residues σ (Spot σ × F2)) : keyWords (keyOf T) = toWords T := keyWords.apply_symm_apply _

def writeTables (T : Residues σ (Spot σ × F2)) : Str (2 * σ.M * (σ.b + σ.b)) :=
  (blocks _ _).symm fun ℓ => Fin.append (toWords T (table.symm ℓ).1 ((table.symm ℓ).2, 0))
    (toWords T (table.symm ℓ).1 ((table.symm ℓ).2, 1))

def readTables (x : Str (2 * σ.M * (σ.b + σ.b))) : Residues σ (Spot σ × F2) :=
  residues fun h i => if i.2 = 0 then left (blocks _ _ x (table (h, i.1))) else right (blocks _ _ x (table (h, i.1)))

@[simp] theorem readTables_writeTables (T : Residues σ (Spot σ × F2)) : readTables (writeTables T) = T := by
  refine (congrArg residues (funext₂ fun h ⟨s, c⟩ => ?_)).trans (residues_toWords T)
  rcases F2.eq_zero_or_one c with rfl | rfl <;> simp [writeTables]

/-- The length of `W`. -/
abbrev Sizes.length (σ : Sizes) : ℕ := σ.N * (σ.d * (σ.b + σ.b)) + (σ.N * (σ.b + σ.b) + 2 * σ.M * (σ.b + σ.b))

/-- The public string consists of `ρ₀`, the vector `p` and the masked tables. -/
def publish (ρ₀ : PublicCoins σ) (p : Fin σ.N → ZMod σ.Q) (T : Residues σ (Spot σ × F2)) : Str σ.length :=
  Fin.append ρ₀ (Fin.append (writeVector p) (writeTables T))

/-- The compiler's private choices: the vector `z`, the noise `(e₀, e)`, and the randomness of the masks. -/
abbrev Secret (σ : Sizes) : Type := (Fin σ.d → ZMod σ.Q) × (Fin (σ.N + 1) → ℤ) × Residues σ (Spot σ)

/-- The public string for the key `k`. -/
def compile (ρ₀ : PublicCoins σ) (k : Key σ.params) : Secret σ → Str σ.length
  | (z, e, x) => publish ρ₀ (fun i => readMatrix ρ₀ i ⬝ᵥ z + e i.succ) (residues (keyWords k) + masks z (e 0) x)

/-! ## The program -/

/-- Pass `h` of the program adds up the masked entries at the addresses `c`, and takes away `± offset`. -/
def programPass (T : Residues σ (Spot σ × F2)) (c : Fin 2 → Spot σ → F2) (offset : ZMod σ.Q) (h : Fin 2) (y : Str σ.b) :
    Str σ.b := toWord σ.b (residue (σ.q h) y + ∑ s, T h (s, c h s) - sign h * reduce h offset)

/-- The program makes both passes, with the offset `⟨p, r⟩`. -/
def program (A : Rows σ) (p : Fin σ.N → ZMod σ.Q) (T : Residues σ (Spot σ × F2)) : State σ → State σ
  | (y, r, w) =>
    let pass := programPass T (address (hash A r) w) (subsetSum r p)
    (pass 1 (pass 0 y), r, shift (hash A r) 2 w)

/-- The program that `W` describes. -/
def run (W : Str σ.length) (v : Block σ.params) : Block σ.params :=
  pack (program (readMatrix (left W)) (readVector (left (right W))) (readTables (right (right W))) (pack.symm v))

/-! ## The compiler -/

/-- The compiler's private choices as they come from fair coins, with strings in place of residues. -/
abbrev Seed (σ : Sizes) : Type := Str (σ.d * (σ.b + σ.b)) × (Fin (σ.N + 1) → ℤ) × Words σ (Spot σ)

def Seed.secret (s : Seed σ) : Secret σ := (readVector s.1, s.2.1, residues s.2.2)

/-- The strings are uniform, and the noise is drawn from `χ`. -/
def seedLaw (σ : Sizes) (χ : Law ℤ) : Law (Seed σ) := (unif _).prod ((χ.iid _).prod (unif _))

/-- The compiler, for a given way `seed` of making its private choices from `r` fair coins. -/
abbrev compiler {r : ℕ} (seed : Str r → Seed σ) : Generator σ.params where
  r₀ := σ.N * (σ.d * (σ.b + σ.b))
  r₁ := r
  length := σ.length
  key ρ := ρ.2.1
  pub ρ := compile ρ.1 ρ.2.1 (seed ρ.2.2).secret
  round W := rounds (readMatrix (left W))
  inverse W := inverseRounds (readMatrix (left W))
  program := run
  inverse_round _ _ _ := by simp [rounds, inverseRounds]

@[simp] theorem left_compile (ρ₀ : PublicCoins σ) (k : Key σ.params) (secret : Secret σ) : left (compile ρ₀ k secret) = ρ₀ :=
  left_append ..

theorem isCompiler {r : ℕ} (seed : Str r → Seed σ) : (compiler seed).IsCompiler where
  key _ _ _ := rfl
  round _ _ _ := by simp
  included _ _ _ := ⟨_, (List.ofFn_fin_append ..).symm⟩

end WhiteBox.Lattice
