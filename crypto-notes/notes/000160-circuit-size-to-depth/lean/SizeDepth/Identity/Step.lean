import SizeDepth.Identity.Packing

/-!
# Ciphertext first, pad later

This file has the paper's one idea. A computation is cut into *blocks*, and `K` consecutive blocks form a *phase*. The formula
sums over the contents of `K` *registers*, each of which holds a guess. Block `v` uses the register `v mod K`.

Let `Ψ` be the rest of the computation after block `v`. It needs the value `x` of that block at once, but it needs the content
`r` of the block's register only `K` blocks later. So `r` is borrowed as a one-time pad for `x`:

    ∑_r Ψ(x, r)  =  ∑_λ ∑_r Ψ(x + λ r, r)  =  ∑_λ ∑_y Ψ(y, (y + x) / λ).

The first equality is interpolation, and the second chooses the ciphertext `y` first and works out the pad afterwards. The
exact form is `sum_eliminate`. The nonzero scalar `λ` is called `c` in the code.

Blocks are numbered from 0. Where the paper has one set of variables for each register, we give a register new variables
each time that it is updated. Then a single weight function bounds the degree in all phases.
-/

noncomputable section

namespace SizeDepth

open Complexity Finset MvPolynomial

/-- The idea in its plain form, equation (2.2), for vectors over a field and a function `Q` of low degree in its first argument.
The rest of this file proves it again for polynomials in bits. -/
theorem recycle_guess {F V : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra F2 F] [AddCommGroup V] [Module F V] [Fintype V]
    (Q : V → V → F) (x : V) {d : ℕ} (degree : ∀ r, IsPolynomial d fun c : F => Q (x + c • r) r) (low : d < Fintype.card F - 1) :
    ∑ r, Q x r = ∑ c : Fˣ, ∑ y, Q y ((c : F)⁻¹ • (y - x)) :=
  calc ∑ r, Q x r
    _ = ∑ c : Fˣ, ∑ r, Q (x + (c : F) • r) r := by
      rw [sum_comm]
      exact sum_congr rfl fun r _ => by rw [(degree r).sum_units low, zero_smul, add_zero]
    _ = ∑ c : Fˣ, ∑ y, Q y ((c : F)⁻¹ • (y - x)) := sum_congr rfl fun c _ =>
      sum_nbij' (x + (c : F) • ·) (fun y => (c : F)⁻¹ • (y - x)) (by simp) (by simp) (by simp [smul_smul]) (by simp [smul_smul])
        (by simp [smul_smul])

variable {W u m K : ℕ}

/-- A computation on a fixed input, cut into blocks of `W` words of `u` bits. Each bit of a block is a polynomial of degree at
most `m` in the earlier blocks (Lemma 6.4). -/
structure Blocks (W u m : ℕ) where
  value : ℕ × Fin W × Fin u → F2
  poly : ℕ → Fin W → Fin u → MvPolynomial (ℕ × Fin W × Fin u) F2
  degree : ∀ v j i, DegreeLE {n | n.1 < v} 1 m (poly v j i)
  correct : ∀ v j i, eval value (poly v j i) = value (v, j, i)

/-- The variables of the polynomials `Ψ`. -/
inductive Var (W u : ℕ)
  /-- `X_v[j, i]`, a bit of block `v`. -/
  | block (n : ℕ × Fin W × Fin u)
  /-- `T[j, q]`, a bit of the register of block `v` at the time when that block reads it. -/
  | register (v : ℕ) (j : Fin W) (q : Fin (2 * u))

namespace Var

/-- What is known when block `v` begins: the earlier blocks, and the `K` registers. -/
def known (K v : ℕ) : Set (Var W u) := {V | match V with | block n => n.1 < v | register v' _ _ => v ≤ v' ∧ v' < v + K}

@[simp] theorem block_mem {v n} : (block n : Var W u) ∈ known K v ↔ n.1 < v := .rfl
@[simp] theorem register_mem {v v' j q} : (register v' j q : Var W u) ∈ known K v ↔ v ≤ v' ∧ v' < v + K := .rfl

/-- The weight grows by a factor `m` from each phase of `K` blocks to the next, and not within a phase. -/
def weight (m K : ℕ) : Var W u → ℕ
  | block (v, _) | register v _ _ => m ^ (v / K)

end Var

/-- `K` consecutive blocks have different registers. -/
theorem register_ne [NeZero K] {v v' : ℕ} (lt : v < v') (close : v' < v + K) : Fin.ofNat K v' ≠ Fin.ofNat K v := fun eq => by
  have := Nat.sub_mod_eq_zero_of_mod_eq (congrArg Fin.val eq)
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

namespace Blocks

variable [NeZero u] (B : Blocks W u m) (P : Packing u) (K : ℕ)

/-- The substitution `σ` for block `v` and the scalar `c` (Definition 6.7). The block is replaced by what its register unpacks
to, and the next content of that register by `(register + pack f_v) / c`. -/
def substitution (v : ℕ) (c : P.Fˣ) : Var W u → MvPolynomial (Var W u) P.F
  | .block (v', j, i) => if v' = v then ∑ q, C (P.unpack i (P.β q)) * X (.register v j q) else X (.block (v', j, i))
  | .register v' j p =>
    if v' = v + K then ∑ q, P.bit p (P.β q / c) •
      (X (.register v j q) + ∑ i, P.bit q (P.e i) • aeval (fun n => X (.block n)) (B.poly v j i))
    else X (.register v' j p)

/-- Removing block `v` from `Ψ`: substitute, and project the coefficients back to bits. -/
def eliminate (v : ℕ) (c : P.Fˣ) (Ψ : MvPolynomial (Var W u) F2) : MvPolynomial (Var W u) F2 :=
  project (P.bit 0) (aeval (B.substitution P K v c) Ψ)

variable {P K} [NeZero K] [NeZero m] {v D : ℕ} {Ψ : MvPolynomial (Var W u) F2}

/-! ## The degree does not grow -/

theorem degree_substitution (c : P.Fˣ) (h : DegreeLE (Var.known K (v + 1)) (Var.weight m K) D Ψ) :
    DegreeLE (Var.known K v) (Var.weight m K) D (aeval (B.substitution P K v c) Ψ) := by
  have pos := NeZero.pos K
  have smul {d} {p : MvPolynomial (Var W u) P.F} (b : F2) (h : DegreeLE (Var.known K v) (Var.weight m K) d p) :
      DegreeLE (Var.known K v) (Var.weight m K) d (b • p) := h.of_support_subset support_smul
  refine (h.subst 1 ?_).mono (one_mul D).le
  rintro (⟨v', j, i⟩ | ⟨v', j, p⟩) known <;> rw [one_mul, substitution] <;> split_ifs with eq
  · exact .sum fun q => .const_mul _ (.var (by simpa) (eq ▸ le_rfl))
  · exact .var (by simp at known ⊢; omega) le_rfl
  · -- The block polynomial multiplies the degree by `m`, but it goes to a variable of the next phase.
    rw [eq, Var.weight, Nat.add_div_right _ pos, pow_succ]
    refine .sum fun q => smul _ (.add (.var (by simpa) (Nat.le_mul_of_pos_right _ (NeZero.pos m))) (.sum fun i => smul _ ?_))
    refine (B.degree v j i).subst _ fun n (earlier : n.1 < v) => .var earlier ?_
    simpa [Var.weight] using Nat.pow_le_pow_right (NeZero.pos m) (Nat.div_le_div_right earlier.le)
  · exact .var (by simp at known ⊢; omega) le_rfl

/-- Lemma 6.8: removing a block does not increase the weighted degree. -/
theorem degree_eliminate (c : P.Fˣ) (h : DegreeLE (Var.known K (v + 1)) (Var.weight m K) D Ψ) :
    DegreeLE (Var.known K v) (Var.weight m K) D (B.eliminate P K v c Ψ) :=
  (B.degree_substitution c h).project _

/-! ## Values -/

/-- A value of the new polynomial is the projection of a value of the old one. The point `a'` comes from `a` by reading the
register of block `v` and then updating it. -/
theorem apply_aeval_eliminate {A : Type} [CommRing A] [Algebra F2 A] (c : P.Fˣ)
    (h : DegreeLE (Var.known K (v + 1)) (Var.weight m K) D Ψ) (φ : P.F →ₐ[F2] A) (ℓ : A →ₗ[F2] F2) (M : Submonoid A)
    (indep : ∀ z, ∀ ρ ∈ M, ℓ (φ z * ρ) = P.bit 0 z * ℓ ρ) {a a' : Var W u → A} (mem : ∀ V ∈ Var.known K v, a V ∈ M)
    (read : ∀ j i, a' (.block (v, j, i)) = ∑ q, φ (P.unpack i (P.β q)) * a (.register v j q))
    (update : ∀ j p, a' (.register (v + K) j p) = ∑ q, P.bit p (P.β q / c) •
      (a (.register v j q) + ∑ i, P.bit q (P.e i) • aeval (fun n => a (.block n)) (B.poly v j i)))
    (others : ∀ V ∈ Var.known K v, V ∈ Var.known K (v + 1) → a' V = a V) :
    ℓ (aeval a (B.eliminate P K v c Ψ)) = ℓ (aeval a' Ψ) := by
  rw [eliminate, (B.degree_substitution c h).apply_aeval_project _ φ ℓ M indep mem, comp_aeval_apply]
  refine congrArg ℓ (h.aeval_congr ?_)
  rintro (⟨v', j, i⟩ | ⟨v', j, p⟩) known <;> rw [substitution] <;> split_ifs with eq
  · simp only [eq, read, map_sum, map_mul, aevalTower_C, aevalTower_X]
  · rw [aevalTower_X, others _ (by simp at known ⊢; omega) known]
  · simp only [eq, update, map_sum, map_smul, map_add, comp_aeval_apply, aevalTower_X]
  · rw [aevalTower_X, others _ (by simp at known ⊢; omega) known]

/-- The true values of the blocks, and the contents `τ` of the registers. Block `v` uses the register `v mod K`. -/
def point (τ : Fin K → Fin W → P.F) : Var W u → F2
  | .block n => B.value n
  | .register v j q => P.bit q (τ (.ofNat K v) j)

/-- The ciphertext `x + c r`, where `x` is block `v` and the pad `r` is the content of its register. -/
def ciphertext (v : ℕ) (c : P.F) (τ : Fin K → Fin W → P.F) (j : Fin W) : P.F :=
  P.pack (fun i => B.value (v, j, i)) + c * τ (.ofNat K v) j

/-- The same point, with the unpacked ciphertext in the place of block `v`. -/
def encrypted (v : ℕ) (τ : Fin K → Fin W → P.F) (c : P.F) : Var W u → P.F
  | .block (v', j, i) => if v' = v then P.unpack i (B.ciphertext v c τ j) else algebraMap F2 _ (B.value (v', j, i))
  | V => algebraMap F2 _ (B.point τ V)

/-- Storing the ciphertext in the register, in the place of the pad. -/
def store (v : ℕ) (c : P.Fˣ) (τ : Fin K → Fin W → P.F) : Fin K → Fin W → P.F :=
  Function.update τ (.ofNat K v) (B.ciphertext v c τ)

/-- **Step 1.** `Ψ` can work on the ciphertext, if we sum over the scalars. -/
theorem interpolate (h : DegreeLE (Var.known K (v + 1)) (Var.weight m K) (2 ^ u) Ψ) (τ : Fin K → Fin W → P.F) :
    eval (B.point τ) Ψ = ∑ c : P.Fˣ, P.bit 0 (aeval (B.encrypted v τ c) Ψ) := by
  have const (z : P.F) : IsPolynomial (2 ^ (u - 1)) fun _ => z := ⟨.C z, by simp, by simp⟩
  have line (V) : IsPolynomial (2 ^ (u - 1)) (B.encrypted v τ · V) := by
    rcases V with ⟨v', j, i⟩ | _
    · by_cases eq : v' = v <;> simp only [encrypted, eq, ↓reduceIte]
      exacts [P.isPolynomial_unpack .., const _]
    · exact const _
  have plain : B.encrypted v τ 0 = fun V => Algebra.ofId F2 P.F (B.point τ V) := by
    funext V
    rcases V with ⟨v', j, i⟩ | _ <;> simp +contextual [encrypted, ciphertext, point, P.unpack_pack]
  have positive (V : Var W u) : 0 < V.weight m K := by cases V <;> exact Nat.pow_pos (NeZero.pos m)
  rw [← map_sum, (h.isPolynomial positive line).sum_units P.degree_lt_card, plain, ← comp_aeval_apply]
  exact (P.bit_algebraMap _).symm

/-- **Step 2.** With the ciphertext in the register, the new polynomial works out the pad. -/
theorem eval_store (h : DegreeLE (Var.known K (v + 1)) (Var.weight m K) D Ψ) (c : P.Fˣ) (τ : Fin K → Fin W → P.F) :
    eval (B.point (B.store v c τ)) (B.eliminate P K v c Ψ) = P.bit 0 (aeval (B.encrypted v τ c) Ψ) := by
  have stored (j q) : B.point (B.store v c τ) (.register v j q) = P.bit q (B.ciphertext v c τ j) := by
    rw [point, store, Function.update_self]
  rw [← B.apply_aeval_eliminate c h (.id F2 _) (P.bit 0) (MonoidHom.mrange (algebraMap F2 P.F))
    (a := fun V => Algebra.ofId F2 P.F (B.point (B.store v c τ) V)), ← comp_aeval_apply]
  · exact (P.bit_algebraMap _).symm
  · rintro z _ ⟨b, rfl⟩
    rw [P.bit_algebraMap, AlgHom.id_apply, mul_comm z, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  · exact fun V _ => ⟨_, rfl⟩
  · intro j i
    rw [encrypted, ite_eq_left rfl, ← P.sum_bit_smul]
    simp only [stored, Algebra.smul_def, Algebra.ofId_apply, AlgHom.id_apply, mul_comm]
  · intro j p
    have pad : τ (.ofNat K (v + K)) j = (B.ciphertext v c τ j + P.pack fun i => B.value (v, j, i)) / c := by
      rw [ciphertext, add_add_cancel_middle, mul_div_cancel_left₀ _ c.ne_zero]
      exact congrArg (τ · j) (Fin.ext (Nat.add_mod_right v K))
    simp only [← comp_aeval_apply, ← map_smul, ← map_sum, ← map_add]
    refine congrArg (algebraMap F2 P.F) ?_
    have correct (i) : aeval (fun n => B.point (B.store v c τ) (.block n)) (B.poly v j i) = B.value (v, j, i) :=
      B.correct v j i
    rw [point, pad, P.bit_div]
    simp only [stored, correct, map_add, map_sum, map_smul, P.bit_pack, smul_eq_mul]
  · rintro (⟨v', j, i⟩ | ⟨v', j, q⟩) before after
    · exact ite_eq_right (ne_of_lt before)
    · simp only [encrypted, point, store, Function.update_of_ne (register_ne after.1 before.2), Algebra.ofId_apply]

omit [NeZero m] in
/-- **Step 3.** Whatever the block computes, the ciphertext runs through all values as the pad does. -/
theorem store_bijective (v : ℕ) (c : P.Fˣ) : (B.store (K := K) v c).Bijective := by
  refine Finite.injective_iff_bijective.1 fun τ τ' eq => funext₂ fun κ j => ?_
  have := congrFun₂ eq κ j
  by_cases own : κ = .ofNat K v
  · subst own
    simpa only [store, Function.update_self, ciphertext, add_right_inj, Units.mul_right_inj] using this
  · simpa only [store, Function.update_of_ne own] using this

/-- **Recycling a guess** (equation (2.2), and the induction step of Lemma 6.9). The sum over the registers is unchanged when
a block is removed, at the price of a sum over one scalar. -/
theorem sum_eliminate (h : DegreeLE (Var.known K (v + 1)) (Var.weight m K) (2 ^ u) Ψ) :
    ∑ τ : Fin K → Fin W → P.F, eval (B.point τ) Ψ =
      ∑ c : P.Fˣ, ∑ τ : Fin K → Fin W → P.F, eval (B.point τ) (B.eliminate P K v c Ψ) :=
  calc ∑ τ : Fin K → Fin W → P.F, eval (B.point τ) Ψ
    _ = ∑ c : P.Fˣ, ∑ τ : Fin K → Fin W → P.F, P.bit 0 (aeval (B.encrypted v τ c) Ψ) := by
      simp only [B.interpolate h]; exact sum_comm
    _ = ∑ c : P.Fˣ, ∑ τ : Fin K → Fin W → P.F, eval (B.point (B.store v c τ)) (B.eliminate P K v c Ψ) := by
      simp only [B.eval_store h]
    _ = _ := sum_congr rfl fun c _ =>
      (B.store_bijective v c).sum_comp fun τ => eval (B.point τ) (B.eliminate P K v c Ψ)

end Blocks

end SizeDepth
