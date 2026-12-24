import KRW.Encryption.Nesting
import KRW.Encryption.Opening

/-!
# Apply `f` first, decrypt later (Lemma 9.5 and Theorem 9.3)

A formula that is given `m` puzzles evaluates `f` on the ciphertexts while it recovers the keys. So the two costs combine as a
maximum and not as a sum.
-/

noncomputable section

namespace KRW

open Complexity Matrix Measure

variable {ι κ : Type} [Finite ι] [Finite κ] {M : Measure} {m l t : ℕ} {d d' : ℝ}

/-- A formula of cost `d` finds `f` of the plaintexts from valid puzzles. In the paper's words, `M(f ⋄ Rec) ≤ d`. -/
def Measure.Evaluates (M : Measure) (l t : ℕ) (d : ℝ) (f : BoolFn ι) : Prop :=
  ∃ q : (ι → Puzzle l t) → Prop, M.Decides d q ∧ ∀ χ b, (∀ i, Puzzle.Holds (χ i) (b i)) → (q χ ↔ f b = true)

/-- A puzzle that does not hide its plaintext. -/
def Puzzle.plain (μ : F2) : Puzzle l t := ((⟨1, isUnitriangular_one⟩, 0), 0, μ • 1)

theorem Puzzle.holds_plain (b : Bool) : (Puzzle.plain (toF2 b) : Puzzle l t).Holds b := by simp [Holds, Encrypts, plain]

namespace Measure.Evaluates

variable {f : BoolFn ι}

theorem mono (h : M.Evaluates l t d f) (le : d ≤ d') : M.Evaluates l t d' f := Exists.imp (fun _ h => ⟨h.1.mono le, h.2⟩) h

theorem comp_proj (h : M.Evaluates l t d f) (φ : (κ → Bool) → ι → Bool) (hφ : IsProj φ := by fun_prop) :
    M.Evaluates l t d fun x => f (φ x) := by
  have wire (i : ι) : ∃ ψ : (κ → Puzzle l t) → Puzzle l t, IsProj ψ ∧
      ∀ χ b, (∀ j, Puzzle.Holds (χ j) (b j)) → (ψ χ).Holds (φ b i) := by
    rcases hφ ⟨i, ()⟩ with ⟨j, e⟩ | ⟨c, e⟩
    · refine ⟨fun χ => χ j.1, .apply _, fun χ b holds => ?_⟩
      rw [Puzzle.Holds, ← show toF2 (b j.1) = toF2 (φ b i) from congrFun e b]
      exact holds j.1
    · refine ⟨fun _ => .plain c, .const _, fun χ b _ => ?_⟩
      rw [show c = toF2 (φ b i) from congrFun e b]
      exact Puzzle.holds_plain _
  choose ψ proj holds using wire
  obtain ⟨q, cheap, right⟩ := h
  exact ⟨_, cheap.comp_proj (fun χ i => ψ i χ) (.pi proj), fun χ b hχ => right _ _ fun i => holds i χ b hχ⟩

/-- Evaluating `f` under encryption is no easier than evaluating it in the clear. -/
theorem of_le (h : M.Evaluates l t d f) : M.of f ≤ d := by
  obtain ⟨q, cheap, right⟩ := h
  have plain : IsProj (Puzzle.plain (l := l) (t := t)) := (IsProj.const _).prodMk <| (IsProj.const _).prodMk <|
    isProj_matrix fun i j => by
      simpa only [Matrix.smul_apply, smul_eq_mul, mul_comm] using IsProj.const_mul ((1 : Matrix _ _ F2) i j) .id
  exact of_le_iff.2 ((cheap.comp_proj (fun (x : ι → Bool) i => .plain (toF2 (x i)))
    (.pi fun i => plain.comp (isProj_toF2 (.apply i)))).congr fun x => right _ x fun _ => Puzzle.holds_plain _)

/-- If `Ψ` reduces `g` to opening a puzzle (Definition 11.9), then `f ⋄ g` can be evaluated in the same way. -/
theorem ofPartial_comp_le {g : PartialFn κ} {Ψ : (κ → Bool) → Puzzle l t} (h : M.Evaluates l t d f) (hΨ : M.Computes d' Ψ)
    (holds : ∀ y, ∀ b ∈ g y, (Ψ y).Holds b) : M.ofPartial (f.toPartial ⋄ₚ g) ≤ d + d' := by
  obtain ⟨q, cheap, right⟩ := h
  have all : M.Computes d' fun (x : ι × κ → Bool) i => Ψ fun j => x (i, j) :=
    .pi hΨ.nonneg fun i => hΨ.comp_proj fun (x : ι × κ → Bool) j => x (i, j)
  refine ofPartial_le_iff.2 ⟨_, cheap.comp all, fun x b hb => ?_⟩
  obtain ⟨y, hy, hb⟩ := PartialFn.mem_comp.1 hb
  exact mem_toPartial.1 hb ▸ right _ y fun i => holds _ _ (hy i)

/-- The inner function may check a proof that its puzzle is valid, and have the value `0` if the check fails. -/
theorem of_comp_checked_le {α : Type} [Bits α] [Readable α] {accepts value : α → Prop} (h : M.Evaluates l t d f)
    (check : M.Decides d' accepts) {χ : α → Puzzle l t} (hχ : IsProj χ)
    (sound : ∀ x, accepts x → ∃ b, (χ x).Holds b ∧ (value x ↔ b = true)) :
    M.of (f ⋄ asFn fun x => accepts x ∧ value x) ≤ d + (d' + 2) := by
  classical
  rw [← ofPartial_toPartial, ← toPartial_comp]
  refine h.ofPartial_comp_le ((Computes.ite check ((Computes.proj hχ).mono check.nonneg)
    (.const check.nonneg (.plain (toF2 false)))).comp_proj fun y => read y) fun y _ hb => ?_
  obtain rfl := mem_toPartial.1 hb
  by_cases ok : accepts (read y)
  · obtain ⟨b, holds, e⟩ := sound _ ok
    simpa [asFn, ok, e] using holds
  · simpa [asFn, ok] using Puzzle.holds_plain (l := l) (t := t) false

end Measure.Evaluates

section Decrypt
variable {Λ α : Type} [Fintype Λ] [DecidableEq Λ] [Bits α]

omit [DecidableEq Λ] in
theorem lg_card_coord (ht : 2 ≤ t) (h : m * Fintype.card Λ ≤ t) : lg (Fintype.card (Coord m Λ)) ≤ 2 * lg t := by
  exact_mod_cast lg_le_of_le_pow (m := Fintype.card (Coord m Λ)) (n := t) (k := 2) (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; nlinarith)

/-- The keys and the encrypted result are computed side by side, and one short decryption follows. -/
theorem Nesting.decides_decrypt (N : Nesting m Λ (Fin t)) (hm : 2 ≤ m) (ht : 2 ≤ t) (h : m * Fintype.card Λ ≤ t)
    {keys : α → Fin m → Matrix (Fin t) Λ F2} {result : α → Coord m Λ → F2} (hk : M.Computes d keys) (hr : M.Computes d' result) :
    M.Decides (max d d' + 21 * (lg m * lg t)) fun x => N.row (keys x) ⬝ᵥ result x = 1 := by
  have a := one_le_lg hm
  have b := one_le_lg ht
  have ab := mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)
  have row := ((N.computes_row le_rfl (lg_card_coord ht h)).comp hk).mono (d' := max d d' + 14 * (lg m * lg t))
    (by linarith [le_max_left d d'])
  exact (row.dotProduct (lg_card_coord ht h) (hr.mono (by linarith [le_max_right d d']))).eq_one.mono (by linarith)

end Decrypt

/-- **Lemma 9.5.** Sum the nested ciphertexts over the truth table of `f`. -/
theorem evaluates_any : ∃ C : ℕ, ∀ (M : Measure) (m u t : ℕ) (f : BoolFn (Fin m)), 2 ≤ m → m * 2 ^ u ≤ t →
    M.Evaluates (2 ^ u) t (max (Δ M u) (2 * m) + C * (lg m * lg t)) f := by
  refine ⟨37, fun M m u t f hm hu => ?_⟩
  have ht : 2 ≤ t := by nlinarith [Nat.one_le_two_pow (n := u)]
  have fits : m * Fintype.card (Fin (2 ^ u)) ≤ t := by simpa using hu
  obtain ⟨N⟩ := nonempty_nesting (m := m) (Λ := Fin (2 ^ u)) (T := Fin t) (by omega) (by simpa using hu)
  -- Adding `(aᵢ + 1) I` turns the `i`-th ciphertext into one for the bit "`μᵢ = aᵢ`".
  let equals (a : Fin m → Bool) (χ : Fin m → Puzzle (2 ^ u) t) (i : Fin m) := (χ i).2 + (0, (toF2 (a i) + 1) • 1)
  have keys : M.Computes (Δ M u) fun (χ : Fin m → Puzzle (2 ^ u) t) i => (χ i).key :=
    .pi (Δ_nonneg M u) fun i => (computes_mul_inv M u (Fin t)).comp_proj fun χ : Fin m → Puzzle (2 ^ u) t => (χ i).1
  have column (a : Fin m → Bool) := (N.computes_column (M := M) le_rfl (lg_card_coord ht fits)).comp (φ := equals a)
    (.pi le_rfl fun i => (Computes.proj (φ := fun χ : Fin m → Puzzle (2 ^ u) t => (χ i).2)).add_const _)
  have result := Computes.sum (s := {a | f a}) (b := m) (column default).nonneg
    (lg_le_natCast_iff.2 ((Finset.card_le_univ _).trans (by simp))) fun a _ => column a
  refine ⟨_, (N.decides_decrypt hm ht fits keys result).mono ?_, fun χ b holds => ?_⟩
  · have a := one_le_lg hm
    have b := one_le_lg ht
    have ab := mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)
    push_cast
    rw [← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith [le_max_left (Δ M u) (2 * m), le_max_right (Δ M u) (2 * m)]
  · have term (a : Fin m → Bool) : (N.row fun i => (χ i).key) ⬝ᵥ N.column (equals a χ) = if b = a then 1 else 0 := by
      rw [N.row_dotProduct_column (μ := fun i => toF2 (b i) + (toF2 (a i) + 1)) fun i => by
        simp [Encrypts, equals, show (χ i).2.2 = _ from holds i, add_smul, add_assoc]]
      exact (F2.prod_eq_ite _ _ (funext_iff.trans (forall_congr' fun i => by
        simp only [Finset.mem_univ, true_imp_iff]; cases b i <;> cases a i <;> decide))).symm
    simp only [dotProduct_sum, term, Finset.sum_ite_eq]
    simp

/-- **Theorem 9.3(b).** For the partial function `g` that opens puzzles, `M(f ⋄ g) ≤ max {M(g), 2m} + O(log m log t)`. -/
theorem maximum_instead_of_sum : MaximumInsteadOfSum := by
  obtain ⟨C, evaluates⟩ := evaluates_any
  obtain ⟨C', hard⟩ := opening_is_one_inversion
  refine ⟨C + 2 * C', fun M m u t f hm hu => ?_⟩
  have ht : 2 ≤ t := by nlinarith [Nat.one_le_two_pow (n := u)]
  refine ((evaluates M m u t f hm hu).ofPartial_comp_le (.proj Puzzle.isProj_ofBits)
    fun _ _ => (Puzzle.mem_recover (by omega)).1).trans ?_
  have size : lg (2 * 2 ^ u * t) ≤ (2 : ℕ) * lg t :=
    lg_le_of_le_pow (sq t ▸ Nat.mul_le_mul_right t ((Nat.mul_le_mul_right _ hm).trans hu))
  have lower := (sub_le_sub_left (mul_le_mul_of_nonneg_left size C'.cast_nonneg) _).trans (hard M u t (by omega)).1
  have gap : (0 : ℝ) ≤ C' * lg t := by positivity
  have := mul_le_mul_of_nonneg_right (one_le_lg hm) gap
  push_cast at lower ⊢
  rw [add_zero, ← le_sub_iff_add_le, max_le_iff]
  constructor <;>
    linarith [le_max_left (M.ofPartial (recover (2 ^ u) t)) (2 * m), le_max_right (M.ofPartial (recover (2 ^ u) t)) (2 * m)]

end KRW
