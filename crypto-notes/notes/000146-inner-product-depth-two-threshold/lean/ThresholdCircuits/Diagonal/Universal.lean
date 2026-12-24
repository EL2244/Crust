import ThresholdCircuits.Diagonal.Load
import ThresholdCircuits.Tower.Memory

/-!
# The universal tiling

One tiling, with the same formula at every vertex, computes the value of every program that is short and fast enough.
The program is given in the input, which is the very input that the program reads. If each processor makes `T` steps,
then the tokens have `T poly(w)` bits, where `w` is the length of a word.
-/

noncomputable section

namespace ThresholdCircuits

open Finset

/-- The cells that the formula at a vertex reads: its input, its token, and the tokens of its neighbours, one bit to a
cell. -/
def vertexCells {I Gen : Type} {N : ℕ} (p : (I → Bool) × Bits N × (Gen → Bits N)) : I ⊕ Fin N ⊕ Gen × Fin N → ℕ
  | .inl i => (p.1 i).toNat
  | .inr (.inl j) => (p.2.1 j).toNat
  | .inr (.inr (g, j)) => (p.2.2 g j).toNat

namespace Universal

variable {𝒯 : Tower} {w r D P T n t overhead : ℕ} {Common : Type} [Fintype Common] [DecidableEq (Task w r D P T Common)]
  (mem : 𝒯.Memory (AddrBit w r D) (ValBit w r D) (Task w r D P T Common × Fin 7) n t overhead)
  (input : Own w r D P ⊕ Common → Fin w → Bool)

/-- The entry of a vertex: the tasks of its processor, times its share of the sorting network. -/
def template (y : Own w r D P ⊕ Common → Bool) (z : Bits mem.bits) (nb : 𝒯.Gen → Bits mem.bits) : ℤ :=
  (∏ k, task input y k (fun s i => z (mem.slot (k, s) (.inl i))) fun s i => z (mem.slot (k, s) (.inr i))) *
    mem.check (y (.inl (.inl ()))) (fun j => if h : j < w then field y 0 ⟨j, h⟩ else false) z nb

/-- An entry has at most twice as many bits as a token. -/
theorem abs_template (few : Fintype.card (Task w r D P T Common) ≤ 2 ^ t) (y z nb) :
    |template mem input y z nb| ≤ 2 ^ (2 * mem.bits) := by
  have large : Fintype.card (ValBit w r D) * 2 ^ t ≤ mem.bits :=
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ le_add_self) mem.le_bits
  rw [template, abs_mul, abs_prod, two_mul, pow_add]
  refine mul_le_mul ((prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => abs_task input y k _ _).trans ?_)
    ((mem.abs_check _ _ _ _).trans (pow_le_pow_right₀ one_le_two large)) (abs_nonneg _) (by positivity)
  rw [prod_const, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_left _ few).trans large)

/-- The formula of an entry is linear in the number of tasks, and polynomial in the lengths of the words. -/
theorem cheap_template (few : Fintype.card (Task w r D P T Common) ≤ 2 ^ t) {m : ℕ} (large : overhead ≤ m)
    (small : Fintype.card (AddrBit w r D) + Fintype.card (ValBit w r D) ≤ m) (seven : 7 ≤ m) :
    Cheap vertexCells (2 * (2 ^ t * (m + 8) ^ 60 + 1)) (2 * (2 ^ t * (m + 8) ^ 60 + 1))
      fun p => template mem input p.1 p.2.1 p.2.2 := by
  have hy (d) : EasyWord (@vertexCells (Own w r D P ⊕ Common) 𝒯.Gen mem.bits) m (d + 1) (·.1) :=
    fun i => .bit (.inl i) fun _ => rfl
  have hz (d) : EasyWord (@vertexCells (Own w r D P ⊕ Common) 𝒯.Gen mem.bits) m (d + 1) (·.2.1) :=
    fun j => .bit (.inr (.inl j)) fun _ => rfl
  have tasks := Cheap.prod_univ fun k : Task w r D P T Common =>
    (shallow_task input (a := fun p s i => p.2.1 (mem.slot (k, s) (.inl i)))
      (c := fun p s i => p.2.1 (mem.slot (k, s) (.inr i))) (le_of_add_le_left small) (le_of_add_le_right small)
      (by simpa) hy (fun d _ _ => hz d _) (fun d _ _ => hz d _) k).cheap
  have check := mem.cheap_check (x := fun p j => if h : j < w then field p.1 0 ⟨j, h⟩ else false)
    (nb := (·.2.2)) large small
    (fun d => hy d (.inl (.inl ()))) (fun d j => by
      by_cases h : j < w
      · simp only [dite_eq_left h]; exact hy d _
      · simp only [dite_eq_right h]; exact .const) hz fun d g j => .bit (.inr (.inr (g, j))) fun _ => rfl
  have := Nat.mul_le_mul_right ((m + 8) ^ 60) few
  exact (tasks.mul check).mono (by omega) (by omega)

/-- The tiling is the mean, over a random memory, of the product of all tasks of all processors. -/
theorem tiling_template (hK : 2 ^ (𝒯.growth * n) ≤ 2 ^ w) {ξ : 𝒯.Position n → Own w r D P → Bool}
    (numbered : Numbered ξ)
    (X : Common → Bool) :
    (𝒯.tiling fun v => template mem input (Sum.elim (fun i => (mem.position v).elim false (ξ · i)) X)) =
      (2 : ℝ) ^ mem.exponent *
        (unif _).ex fun z => ∏ x, ∏ k : Task w r D P T Common, (taskValue input (Sum.elim (ξ x) X) z k : ℝ) := by
  refine Eq.trans (congrArg (fun T => (𝒯.tiling T : ℝ)) ?_) ((mem.value fun x a c =>
    ∏ k, task input (Sum.elim (ξ x) X) k (fun s => a (k, s)) fun s => c (k, s)).trans
      (congrArg _ (Law.ex_congr _ fun z => prod_congr rfl fun x _ => ?_)))
  · funext v z nb
    rcases mem.position v with _ | x
    · refine congrArg₂ (· * mem.check false · z nb) (prod_eq_one fun _ _ => rfl) (funext fun j => by simp [field])
    · refine congrArg₂ (fun a b => _ * mem.check a b z nb) (numbered x).1 (funext fun j => ?_)
      split_ifs with h
      · exact (numbered x).2 _
      · exact (Nat.testBit_lt_two_pow (x.2.trans_le (hK.trans (Nat.pow_le_pow_right two_pos (not_lt.1 h))))).symm
  · rw [← prod_congr rfl fun k _ => sum_task input (Sum.elim (ξ x) X) (numbered x).1 z k, Fintype.prod_sum]
    exact Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun a => Int.cast_prod _ _

/-- A processor has `O(T w)` tasks, so its reads fit into `2 ^ t = O(T w)` slots. -/
theorem Roomy.exists_slots {K : ℕ} (h : Roomy K w D P T) (common : Fintype.card Common ≤ w) :
    ∃ t ≤ w, 7 * Fintype.card (Task w (5 * D + 4) D P T Common) ≤ 2 ^ t ∧ T ≤ 2 ^ t ∧ 2 ^ t ≤ 168 * (T * w) := by
  obtain ⟨message, own⟩ := h.sizes
  have posT := h.one_le_P.trans h.P_le_T
  have := Nat.le_mul_of_pos_right T (show 0 < w by omega)
  have tasks : Fintype.card (Task w (5 * D + 4) D P T Common) ≤ 12 * (T * w) := by
    have := Nat.mul_le_mul_right w h.P_le_T
    have := Nat.le_mul_of_pos_left w posT
    have := h.P_le_T
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have lower := Nat.lt_pow_succ_log_self one_lt_two (168 * (T * w))
  have upper := Nat.pow_log_le_self 2 (x := 168 * (T * w)) (by omega)
  rw [Nat.pow_succ] at lower
  refine ⟨Nat.log 2 (168 * (T * w)), (Nat.pow_le_pow_iff_right one_lt_two).1 ?_, by omega, by omega, upper⟩
  linarith only [upper, h.long, Nat.mul_le_mul_right T h.words, Nat.zero_le (T * w)]

/-- The overhead of the memory is at most the cube of a multiple of `w`. -/
private theorem overhead_le (C : ℕ) (hn : n ≤ w) (ht : t ≤ w) (pos : 1 ≤ w) :
    C * (n + t + 1) ^ 3 + 7 * w + 8 ≤ ((3 * C + 168) * w) ^ 3 := by
  linarith [Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show n + t + 1 ≤ 3 * w by omega) 3),
    Nat.le_self_pow three_ne_zero w, Nat.zero_le (C * w ^ 3), Nat.zero_le (C ^ 2 * w ^ 3), Nat.zero_le (C ^ 3 * w ^ 3)]

private theorem cost_le {m u : ℕ} (slots : 2 ^ t ≤ T * u) (overhead : m + 8 ≤ u ^ 3) (four : 4 ≤ u) :
    2 * (2 ^ t * (m + 8) ^ 60 + 1) ≤ T * u ^ 182 := by
  have h₁ := Nat.mul_le_mul slots (Nat.pow_le_pow_left overhead 60)
  have h₂ : 0 < 2 ^ t * (m + 8) ^ 60 := by positivity
  have h₃ := Nat.mul_le_mul_right (T * u * (u ^ 3) ^ 60) four
  rw [show T * u ^ 182 = u * (T * u * (u ^ 3) ^ 60) by ring]
  omega

end Universal

open Universal in
/-- **The universal tiling.** Write `K = 2 ^ (growth * n)` for the number of processors. The input of a vertex has
`O(P w)` bits, and the tiling runs every program whose routines have size `2 ^ D`, whose length is `K P / 20`, and whose
time is about `K T`. -/
theorem Tower.exists_universal (𝒯 : Tower) : ∃ C : ℕ, ∀ (n w D P T : ℕ) (Common : Type) [Fintype Common],
    Roomy (2 ^ (𝒯.growth * n)) w D P T → Fintype.card Common ≤ w →
    ∃ (Own : Type) (_ : Fintype Own) (N e : ℕ) (template : (Own ⊕ Common → Bool) → Bits N → (𝒯.Gen → Bits N) → ℤ),
      Fintype.card Own ≤ 9 * (P * w) ∧ T ≤ N ∧ N ≤ T * (C * w) ^ 8 ∧ e ≤ 2 * N * 2 ^ (𝒯.growth * n) ∧
      (∀ y z nb, |template y z nb| ≤ 2 ^ (2 * N)) ∧
      Cheap vertexCells (T * (C * w) ^ 182) (T * (C * w) ^ 182) (fun p => template p.1 p.2.1 p.2.2) ∧
      ∀ (prog : Program (𝒯.V n) Own Common) (M : ℕ), prog.Small (2 ^ D) → prog.RunsIn M →
        20 * prog.length ≤ 2 ^ (𝒯.growth * n) * P → M + 2 * Fintype.card prog.Call + 2 ≤ 2 ^ (𝒯.growth * n) * T →
        ∃ ξ, ∀ X, (𝒯.tiling fun v => template (Sum.elim (ξ v) X)) = (2 : ℝ) ^ e * prog.value ξ X := by
  obtain ⟨C, hC⟩ := 𝒯.exists_memory
  refine ⟨3 * C + 168, fun n w D P T Common _ h common => ?_⟩
  let _ := Classical.decEq (Task w (5 * D + 4) D P T Common)
  obtain ⟨message, own⟩ := h.sizes
  have posT := h.one_le_P.trans h.P_le_T
  have long := h.long
  have hK : 2 ^ (𝒯.growth * n) ≤ 2 ^ w := by have := Nat.le_mul_of_pos_right (2 ^ (𝒯.growth * n)) posT; omega
  have hn : n ≤ w := (Nat.le_mul_of_pos_left n 𝒯.growth_pos).trans ((Nat.pow_le_pow_iff_right one_lt_two).1 hK)
  obtain ⟨t, ht, lower, steps, upper⟩ := h.exists_slots common
  have slots := Nat.pow_le_pow_right two_pos ht
  obtain ⟨mem⟩ := hC (AddrBit w (5 * D + 4) D) (ValBit w (5 * D + 4) D) (Task w (5 * D + 4) D P T Common × Fin 7) n t
    (by rw [Fintype.card_prod, Fintype.card_fin]; omega)
  have few : Fintype.card (Task w (5 * D + 4) D P T Common) ≤ 2 ^ t := by omega
  obtain ⟨input⟩ : Nonempty (Own w (5 * D + 4) D P ⊕ Common ↪ (Fin w → Bool)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_sum, Fintype.card_sum] at few
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  -- All the overheads are powers of `u`.
  obtain ⟨u, hu, u₁, u₂⟩ : ∃ u, (3 * C + 168) * w = u ∧ 168 * w ≤ u ∧ C * (n + t + 1) ^ 3 + 7 * w + 8 ≤ u ^ 3 :=
    ⟨_, rfl, Nat.mul_le_mul_right w le_add_self, overhead_le C hn ht (by omega)⟩
  have u₃ : 2 ^ t ≤ T * u := by linarith only [upper, Nat.mul_le_mul_left T u₁]
  have cost := cost_le u₃ u₂ (by omega)
  have bits := mem.le_bits
  have posβ : 0 < Fintype.card (ValBit w (5 * D + 4) D) := Fintype.card_pos
  refine ⟨_, _, mem.bits, mem.exponent + Fintype.card (ValBit w (5 * D + 4) D), template mem input, own, ?_, ?_, ?_,
    abs_template mem input few, hu ▸ (cheap_template mem input few le_self_add (by omega) (by omega)).mono cost cost,
    fun prog M small fast brief time => ?_⟩
  · exact steps.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans bits)
  · rw [hu, show T * u ^ 8 = T * u * u * (u ^ 3) ^ 2 by ring]
    exact mem.bits_le.trans (Nat.mul_le_mul (Nat.mul_le_mul u₃ (by omega)) (Nat.pow_le_pow_left (by omega) 2))
  · have h₁ := mem.exponent_le.trans (Nat.mul_le_mul_right _ bits)
    have h₂ := ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos t)).trans bits).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (𝒯.growth * n)))
    rw [mul_assoc]
    omega
  · obtain ⟨ξ, numbered, run⟩ := exists_loaded h common input mem.position prog small fast brief time
    refine ⟨_, fun X => (tiling_template mem input hK numbered X).trans ?_⟩
    rw [run, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc]

end ThresholdCircuits
