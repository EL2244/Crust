import MerklePuzzles.Graphs.Bilinear
import MerklePuzzles.Cost.Parameters

/-!
# Fast matrix multiplication in any model (Section 8.3)

The recursion of a bilinear algorithm consists of three Kronecker powers, and each is computed one digit at a time. The
paper works modulo a prime. We work modulo a number so large that the factor `Δ ^ h` can be divided out at the end.
-/

noncomputable section
namespace MerklePuzzles

theorem count_pos (J : Type) [Numbered J] [h : Nonempty J] : 0 < count J := h.elim fun j => (number j).pos

variable [Scale] {w t c : ℝ}

theorem Grows.of_le_rpow {f g : ℕ → ℕ} (h : Grows f t) (pos : 0 < w) (le : ∀ N, (g N : ℝ) ≤ (f N : ℝ) ^ w) :
    Grows g (w * t) := by
  refine ⟨mul_nonneg pos.le h.nonneg, fun b hb => ?_⟩
  filter_upwards [h.le (b / w) ((lt_div_iff₀' pos).2 hb)] with N bound
  calc (g N : ℝ) ≤ ((scale N : ℝ) ^ (b / w)) ^ w := (le N).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) bound pos.le)
    _ = _ := by rw [← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ pos.ne']

variable [Model] {T U : ℕ → Type} [∀ N, Stored (T N)] [∀ N, Numbered (T N)] [Index T] [∀ N, Nonempty (T N)]

/-- A set of indices sits inside any larger one. -/
theorem exists_local_retraction [∀ N, Stored (U N)] [∀ N, Numbered (U N)] [Index U]
    (le : ∀ N, count (T N) ≤ count (U N)) :
    ∃ (ι : ∀ N, T N → U N) (π : ∀ N, U N → T N), Local ι ∧ Local π ∧ ∀ N u, π N (ι N u) = u := by
  have := Index.param (J := T)
  exact ⟨fun N u => number.symm ⟨number u, (number u).2.trans_le (le N)⟩,
    fun N z => number.symm ⟨number z % count (T N), Nat.mod_lt _ (count_pos _)⟩, by locality, by locality,
    fun N u => by simp [Nat.mod_eq_of_lt]⟩

/-! ## Matrices that are indexed by strings of digits -/

section
variable (h Q : ℕ → ℕ) [Param h] [Small h] [modulus : Param Q] [∀ N, NeZero (Q N)]

/-- **Yates's algorithm.** A Kronecker power costs about as much as writing down the result. -/
protected theorem Fast.kronecker {α γ : Type} [Stored α] [Numbered α] [Fintype α] [Nonempty α] [Index fun _ => α]
    [Stored γ] [Numbered γ] [Index fun _ => γ] (le : count α ≤ count γ) (M : γ → α → ℤ)
    [Count (fun N => Fin (h N) → α) c] [Count (fun N => Fin (h N) → γ) c] :
    Fast c fun N (f : (Fin (h N) → α) → ZMod (Q N)) => kronecker M f := by
  classical
  obtain ⟨_, _⟩ := modulus.poly
  have := Count.nonneg fun N => Fin (h N) → γ
  obtain ⟨ι, π, _, _, inverse⟩ := exists_local_retraction (T := fun _ => α) (U := fun _ => γ) fun _ => le
  -- The matrix `M` has constantly many entries, each a difference of two constants.
  have : Local fun N (p : γ × α) => (M p.1 p.2 : ZMod (Q N)) :=
    Local.cases (fun (p : γ × α) N _ => (M p.1 p.2 : ZMod (Q N))) (fun p =>
      Local.formula (fun N _ => ((M p.1 p.2).toNat : ZMod (Q N)) - ((-M p.1 p.2).toNat : ZMod (Q N))) fun N _ => by
        rw [← Int.cast_natCast, ← Int.cast_natCast (-M p.1 p.2).toNat, ← Int.cast_sub, Int.toNat_sub_toNat_neg]) .id
  -- Round `t` of the loop applies `M` to the digit `t`.
  have start : Fast c fun N (f : (Fin (h N) → α) → ZMod (Q N)) (z : Fin (h N) → γ) => f fun i => π N (z i) :=
    Fast.of_local
  have next : Fast c fun N (p : ((Fin (h N) → α) → ZMod (Q N)) × ℕ × ((Fin (h N) → γ) → ZMod (Q N)))
      (z : Fin (h N) → γ) =>
      if lt : p.2.1 < h N then
        ∑ a, (M (z ⟨p.2.1, lt⟩) a : ZMod (Q N)) * p.2.2 fun i => if i = ⟨p.2.1, lt⟩ then ι N a else z i
      else 0 := Fast.of_local
  have loop := Fast.loop h (fun N f => partialKronecker M (π N) f)
    (start.of_eq fun N f => funext fun z => (partialKronecker_zero ..).symm) next fun N f t lt =>
      funext fun z => (dite_eq_left lt).trans (partialKronecker_succ M (π N) f (inverse N) ⟨t, lt⟩ z).symm
  exact loop.of_eq fun N f => partialKronecker_last ..

/-- **The recursion costs about as much as its `R ^ h` multiplications.** -/
theorem Bilinear.fast {m R : ℕ} [NeZero m] (A : Bilinear m R) (squares : m * m ≤ R)
    [Count (fun N => Fin (h N) → Fin m) t] (products : Grows (fun N => R ^ h N) c) (le : 2 * t ≤ c) :
    Fast c fun N (Y : ((Fin (h N) → Fin m) → (Fin (h N) → Fin m) → ZMod (Q N)) ×
      ((Fin (h N) → Fin m) → (Fin (h N) → Fin m) → ZMod (Q N))) u v =>
        (A.Δ : ZMod (Q N)) ^ h N * ∑ z, Y.1 u z * Y.2 z v := by
  have : NeZero R := ⟨((Nat.mul_pos (NeZero.pos m) (NeZero.pos m)).trans_le squares).ne'⟩
  have : Count (fun N => Fin (h N) → Fin R) c := ⟨products⟩
  have : Count (fun N => Fin (h N) → Fin m × Fin m) c := ⟨products.of_le fun N => Nat.pow_le_pow_left squares _⟩
  -- Encode both matrices, and multiply.
  have left := (Fast.kronecker (c := c) h Q squares A.a).comp (Fast.of_local
    (f := fun N (Y : ((Fin (h N) → Fin m) → (Fin (h N) → Fin m) → ZMod (Q N)) ×
      ((Fin (h N) → Fin m) → (Fin (h N) → Fin m) → ZMod (Q N))) => byDigits Y.1))
  have right := (Fast.kronecker (c := c) h Q squares A.b).comp (left.step fun _ Y _ => byDigits Y.2)
  have multiplied := (left.pair right).step fun _ _ p s => p.1 s * p.2 s
  -- Decode. The digits of the result are held in the larger alphabet `Fin R`.
  obtain ⟨ι, π, -, -, inverse⟩ :=
    exists_local_retraction (T := fun _ => Fin m × Fin m) (U := fun _ => Fin R) fun _ => squares
  have : Local fun _ (p : Fin m × Fin m) => ι 0 p := Local.cases (fun p _ _ => ι 0 p) (fun _ => .const _) .id
  have decoded := (Fast.kronecker (c := c) h Q le_rfl fun z s => A.c s (π 0 z)).comp multiplied
  refine (decoded.step fun N _ Z (u v : Fin (h N) → Fin m) => Z fun i => ι 0 (v i, u i)).of_eq fun N Y => ?_
  funext u v
  rw [kronecker]
  simp only [inverse]
  exact A.recursion Y.1 Y.2 u v

end

/-! ## Matrices of any size -/

variable [rows : Count T t]

variable (T) in
/-- Rounding the number of rows up to a power of `m` does not change its exponent. -/
theorem exists_digits {m : ℕ} (base : 2 ≤ m) :
    ∃ h, Param h ∧ Small h ∧ (∀ N, count (T N) ≤ m ^ h N) ∧ Grows (fun N => m ^ h N) t := by
  have := Index.param (J := T)
  have := rows.grows
  exact ⟨_, param_digitCount (fun _ => m) (fun N => count (T N)) fun _ => base, inferInstance,
    fun _ => (lt_pow_digitCount base _).le, rows.grows.round_up _⟩

variable [∀ N, Fintype (T N)]

/-- For every exponent `w` above `ω`, a fixed multiple of the product of two matrices is computed, modulo any number, at
the cost `|T| ^ (w + o(1))`. -/
theorem Fast.multipleOfProduct (two : 2 ≤ w) (above : Shared.matMulExponent ℚ < w) :
    ∃ Δ : ℕ → ℕ, Param Δ ∧ (∀ N, 0 < Δ N) ∧ ∀ (Q : ℕ → ℕ) [Param Q] [∀ N, NeZero (Q N)],
      Fast (w * t) fun N (Y : (T N → T N → ZMod (Q N)) × (T N → T N → ZMod (Q N))) u v =>
        (Δ N : ZMod (Q N)) * ∑ z, Y.1 u z * Y.2 z v := by
  have := Count.nonneg T
  have entries : 2 * t ≤ w * t := by gcongr
  -- Take an algorithm for `m × m` matrices, with between `m ^ 2` and `m ^ w` multiplications.
  obtain ⟨m, base, ⟨A⟩⟩ := exists_bilinear above
  have squares : m * m ≤ ⌊(m : ℝ) ^ w⌋₊ := Nat.le_floor <| by
    simpa [sq] using Real.rpow_le_rpow_of_exponent_le (x := m) (by exact_mod_cast one_le_two.trans base) two
  have rank : (⌊(m : ℝ) ^ w⌋₊ : ℝ) ≤ (m : ℝ) ^ w := Nat.floor_le (by positivity)
  generalize ⌊(m : ℝ) ^ w⌋₊ = R at A squares rank
  have : NeZero m := ⟨by omega⟩
  -- Number the rows by strings of `h` digits.
  obtain ⟨h, _, _, enough, strings⟩ := exists_digits T base
  have : Count (fun N => Fin (h N) → Fin m) t := ⟨strings⟩
  obtain ⟨ι, π, _, _, inverse⟩ := exists_local_retraction (T := T) (U := fun N => Fin (h N) → Fin m) enough
  have products : Grows (fun N => R ^ h N) (w * t) := strings.of_le_rpow (by linarith) fun N => by
    push_cast
    rw [← Real.rpow_natCast (m : ℝ), ← Real.rpow_mul (Nat.cast_nonneg m), mul_comm, Real.rpow_mul (Nat.cast_nonneg m),
      Real.rpow_natCast]
    gcongr
  have factor : Poly fun N => A.Δ ^ h N := (Poly.infer fun N => (m ^ h N) ^ A.Δ).of_le fun N => by
    rw [pow_right_comm]
    exact Nat.pow_le_pow_left (Nat.lt_pow_self base).le _
  refine ⟨fun N => A.Δ ^ h N, Param.pow (m := fun _ => A.Δ) factor, fun N => pow_pos A.pos _, fun Q _ _ => ?_⟩
  -- Pad the first matrix with columns of zeros, and multiply.
  have padded : Fast (w * t) fun N (Y : (T N → T N → ZMod (Q N)) × (T N → T N → ZMod (Q N))) =>
    (fun u z => if ι N (π N z) = z then Y.1 (π N u) (π N z) else 0, fun z v => Y.2 (π N z) (π N v)) := Fast.of_local
  have product := (A.fast h Q squares products entries).comp padded
  refine (product.step fun N _ Z (u v : T N) => Z (ι N u) (ι N v)).of_eq fun N Y => ?_
  funext u v
  rw [Nat.cast_pow]
  exact congrArg _ (Fintype.sum_of_injective (ι N) (Function.LeftInverse.injective (inverse N)) _ _
    (fun z other => by dsimp only; rw [ite_eq_right fun e => other ⟨_, e⟩, zero_mul]) fun z => by simp [inverse]).symm

/-- **The product of two matrices of zeros and ones,** over the integers. -/
theorem Fast.matrixProduct (two : 2 ≤ w) (above : Shared.matMulExponent ℚ < w) :
    Fast (w * t) fun N (Y : (T N → T N → Bool) × (T N → T N → Bool)) u v =>
      ∑ z, if Y.1 u z ∧ Y.2 z v then 1 else (0 : ℕ) := by
  have := Index.param (J := T)
  have := Count.nonneg T
  have : 2 * t ≤ w * t := by gcongr
  obtain ⟨Δ, _, pos, product⟩ := Fast.multipleOfProduct (T := T) two above
  -- The entries of the product are at most `|T|`, so nothing is lost modulo `Δ (|T| + 1)`.
  have _ (N) : NeZero (Δ N * (count (T N) + 1)) := ⟨(Nat.mul_pos (pos N) (Nat.succ_pos _)).ne'⟩
  have multiple := (product fun N => Δ N * (count (T N) + 1)).comp (Fast.of_local
    (f := fun N (Y : (T N → T N → Bool) × (T N → T N → Bool)) =>
      (fun u z => if Y.1 u z then 1 else 0, fun z v => if Y.2 z v then 1 else 0)))
  refine (multiple.step fun N _ Z u v => (Z u v).val / Δ N).of_eq fun N Y => ?_
  funext u v
  have few : (∑ z, if Y.1 u z ∧ Y.2 z v then 1 else 0) < count (T N) + 1 :=
    Nat.lt_succ_of_le ((Finset.card_filter ..).symm.trans_le ((Finset.card_le_univ _).trans_eq (card_eq_count _)))
  refine .trans ?_ (Nat.mul_div_cancel_left _ (pos N))
  rw [← ZMod.val_cast_of_lt (Nat.mul_lt_mul_of_pos_left few (pos N)), Nat.cast_mul, Nat.cast_sum]
  congr 3
  exact Finset.sum_congr rfl fun z _ => by by_cases h : Y.1 u z <;> simp [h]

end MerklePuzzles
