import MerklePuzzles.Models.Circuits.Join
import MerklePuzzles.Cost.Numbers

/-!
# Circuits carry out the operations of a model

So far sizes were exact. Here they become exponents. Numbers that are polynomial in `n` have `n ^ o(1)` bits, so each
arithmetic operation has `n ^ o(1)` gates, and sorting `m` numbers takes `m` times as many.
-/

noncomputable section
namespace MerklePuzzles.Circuits

/-! ## Arrays of wires -/

variable {Γ : Type} {A C : Set (Γ → ℕ)}

/-- All entries of an array, with the zeros at its end. -/
def allEntries (x : Γ → Words) : Set (Γ → ℕ) := Set.range fun i γ => x γ i

/-- The zeros at the end of an array are free. -/
theorem Yields.padded {s m : ℕ} {x y : Γ → Words} (h : Yields A s (entries m x)) (same : ∀ γ, ∀ i < m, y γ i = x γ i)
    (zero : ∀ γ i, m ≤ i → y γ i = 0) : Yields A s (allEntries y) := by
  refine (h.union (.of_const (s := 0) (C := {fun _ => 0}) fun _ h => ⟨0, h⟩)).subset ?_
  rintro _ ⟨i, rfl⟩
  rcases lt_or_ge i m with hi | hi
  · exact .inl ⟨i, hi, funext fun γ => same γ i hi⟩
  · exact .inr (funext fun γ => zero γ i hi)

theorem Yields.take {s m : ℕ} {x : Γ → Words} (h : Yields A s (entries m x)) :
    Yields A s (allEntries fun γ => Words.take m (x γ)) :=
  h.padded (fun _ _ hi => ite_eq_left hi) fun _ _ hi => ite_eq_right (not_lt.2 hi)

theorem Fit.mono {v w : ℕ} (h : Fit v A) (le : v ≤ w) : Fit w A :=
  fun f hf γ => (h f hf γ).trans_le (Nat.pow_le_pow_right two_pos le)

theorem Fit.union {v w : ℕ} (hA : Fit v A) (hC : Fit w C) : Fit (v + w) (A ∪ C) :=
  fun f hf => hf.elim (hA.mono (Nat.le_add_right ..) f) (hC.mono (Nat.le_add_left ..) f)

/-- Of the four operations, division takes the most steps. -/
theorem Steps.op (op : Op) {w : ℕ} {f g : Γ → ℕ} (hf : f ∈ A) (hg : g ∈ A) (pos : 0 < w)
    (lt : ∀ γ, op.eval (f γ) (g γ) < 2 ^ w) : Steps w A (w * (w * 8 + 16)) {fun γ => op.eval (f γ) (g γ)} := by
  have := Nat.mul_add w (w * 8) 16
  cases op with
  | add => exact ((of_mem hf).add (of_mem hg) lt).mono (by omega)
  | sub => exact ((of_mem hf).sub (of_mem hg)).mono (by omega)
  | mul => exact (mul hf hg lt).mono (by omega)
  | div => exact div hf hg pos

theorem op_lt (op : Op) {a b B C : ℕ} (ha : a < B) (hb : b < C) : op.eval a b < B * C := by
  have product : (a + 1) * (b + 1) ≤ B * C := Nat.mul_le_mul ha hb
  rw [Nat.succ_mul, Nat.mul_succ] at product
  have := Nat.div_le_self a b
  cases op <;> simp only [Op.eval] <;> omega

/-! ## Exponents -/

variable [Scale] {a b : ℝ} {F G K V Q : Routine} {m B : ℕ → ℕ}

instance {w : ℕ → ℕ} [Small w] : Small fun N => stepSize (w N) := inferInstanceAs (Small fun N => 14 * w N)

/-- Sorting `2 m` items takes `m n ^ o(1)` steps. -/
theorem exists_sorting_length (hm : Grows m a) :
    ∃ r, Small r ∧ Grows (fun N => sortSteps (m N + m N) (r N)) a ∧ ∀ N, m N + m N ≤ 2 ^ r N := by
  have := hm.nonneg
  obtain ⟨c, lt⟩ := (hm.poly.add hm.poly).exists_lt_two_pow
  unfold sortSteps
  exact ⟨fun N => c * logScale N, inferInstance, .infer, fun N => (lt N).le⟩

/-- On arrays of polynomially bounded numbers, the routine has circuits of size `n ^ (a + o(1))`. -/
structure HasCircuits (a : ℝ) (F : Routine) : Prop where
  /-- The output has `n ^ (a + o(1))` entries, -/
  length : ∃ m, Grows m a ∧ ∀ N x i, m N ≤ i → F N x i = 0
  /-- they are polynomially bounded, -/
  bounded : ∀ B, Poly B → ∃ B', Poly B' ∧ ∀ N (x : Words), (∀ i, x i ≤ B N) → ∀ i, F N x i ≤ B' N
  /-- and `n ^ (a + o(1))` gates compute them from the entries of the input. -/
  gates : ∀ B, Poly B → ∃ s, Grows s a ∧ ∀ N {Γ : Type} (x : Γ → Words), (∀ γ i, x γ i ≤ B N) →
    Yields (allEntries x) (s N) (allEntries fun γ => F N (x γ))

namespace HasCircuits

/-- The entries of the output have `n ^ o(1)` bits. -/
theorem width (h : HasCircuits a F) (poly : Poly B) : ∃ w, Small w ∧
    ∀ N {Γ : Type} (x : Γ → Words), (∀ γ i, x γ i ≤ B N) → Fit (w N) (allEntries fun γ => F N (x γ)) := by
  obtain ⟨B', poly, le⟩ := h.bounded B poly
  obtain ⟨c, lt⟩ := poly.exists_lt_two_pow
  refine ⟨fun N => c * logScale N, inferInstance, ?_⟩
  rintro N _ x hx _ ⟨i, rfl⟩ γ
  exact (le N _ (hx γ) i).trans_lt (lt N)

theorem mono (h : HasCircuits a F) (le : a ≤ b) : HasCircuits b F where
  length := h.length.imp fun _ h => ⟨h.1.mono le, h.2⟩
  bounded := h.bounded
  gates B poly := (h.gates B poly).imp fun _ h => ⟨h.1.mono le, h.2⟩

theorem comp (hF : HasCircuits a F) (hG : HasCircuits a G) : HasCircuits a fun N x => G N (F N x) where
  length := hG.length.imp fun _ h => ⟨h.1, fun N _ => h.2 N _⟩
  bounded B poly := by
    obtain ⟨B', poly, le⟩ := hF.bounded B poly
    exact (hG.bounded B' poly).imp fun _ h => ⟨h.1, fun N x hx => h.2 N _ (le N x hx)⟩
  gates B poly := by
    obtain ⟨s, _, first⟩ := hF.gates B poly
    obtain ⟨B', poly, le⟩ := hF.bounded B poly
    obtain ⟨t, _, second⟩ := hG.gates B' poly
    exact ⟨fun N => s N + t N, .infer, fun N _ x hx => (first N x hx).trans (second N _ fun γ => le N _ (hx γ))⟩

/-- An array that depends only on `N` is wired in. -/
theorem fixed {v : ℕ → Words} (hm : Grows m a) (poly : Poly B) (zero : ∀ N i, m N ≤ i → v N i = 0)
    (le : ∀ N i, v N i ≤ B N) : HasCircuits a fun N _ => v N where
  length := ⟨m, hm, fun N _ => zero N⟩
  bounded _ _ := ⟨B, poly, fun N _ _ => le N⟩
  gates _ _ := ⟨m, hm, fun _ _ _ _ => .of_const fun _ ⟨_, h⟩ => ⟨_, h.symm⟩⟩

theorem single (poly : Poly B) : HasCircuits 0 fun N _ => Words.single (B N) :=
  fixed (Grows.const 1) poly (fun _ _ h => ite_eq_right (by omega)) fun N i => by unfold Words.single; split <;> omega

theorem indices (hm : Grows m a) : HasCircuits a fun N _ => Words.take (m N) id :=
  fixed hm hm.poly (fun _ _ h => ite_eq_right (by omega)) fun N i => by unfold Words.take id; split <;> omega

theorem copy (hm : Grows m a) : HasCircuits a fun N x => Words.take (m N) x where
  length := ⟨m, hm, fun _ _ _ h => ite_eq_right (by omega)⟩
  bounded B poly := ⟨B, poly, fun N x hx i => by unfold Words.take; split <;> simp [hx]⟩
  gates _ _ := ⟨m, hm, fun _ _ _ _ => .take (.of_subset fun _ ⟨i, _, h⟩ => ⟨i, h.symm⟩)⟩

/-- One arithmetic circuit for each entry. -/
theorem zip (op : Op) (hF : HasCircuits a F) (hG : HasCircuits a G) :
    HasCircuits a fun N x i => op.eval (F N x i) (G N x i) := by
  obtain ⟨m, hm, zero⟩ : ∃ m, Grows m a ∧ ∀ N x i, m N ≤ i → op.eval (F N x i) (G N x i) = 0 := by
    obtain ⟨m₁, _, zero₁⟩ := hF.length
    obtain ⟨m₂, _, zero₂⟩ := hG.length
    refine ⟨fun N => m₁ N + m₂ N, .infer, fun N x i (h : m₁ N + m₂ N ≤ i) => ?_⟩
    rw [zero₁ N x i (by omega), zero₂ N x i (by omega)]
    cases op <;> rfl
  refine ⟨⟨m, hm, zero⟩, fun B poly => ?_, fun B poly => ?_⟩
  · obtain ⟨B₁, ⟨_, _⟩, le₁⟩ := hF.bounded B poly
    obtain ⟨B₂, ⟨_, _⟩, le₂⟩ := hG.bounded B poly
    exact ⟨fun N => (B₁ N + 1) * (B₂ N + 1), .infer _,
      fun N x hx i => (op_lt op (Nat.lt_succ_of_le (le₁ N x hx i)) (Nat.lt_succ_of_le (le₂ N x hx i))).le⟩
  · obtain ⟨s, _, left⟩ := hF.gates B poly
    obtain ⟨t, _, right⟩ := hG.gates B poly
    obtain ⟨u, _, fitLeft⟩ := hF.width poly
    obtain ⟨v, _, fitRight⟩ := hG.width poly
    obtain ⟨w, _, room⟩ : ∃ w, Small w ∧ ∀ N, u N + v N < w N :=
      ⟨fun N => u N + v N + 1, inferInstance, fun _ => Nat.lt_succ_self _⟩
    refine ⟨fun N => s N + t N + m N * (w N * (w N * 8 + 16)) * stepSize (w N), .infer, fun N _ x hx => ?_⟩
    have fits (i γ) : op.eval (F N (x γ) i) (G N (x γ) i) < 2 ^ w N :=
      (op_lt op (fitLeft N x hx _ ⟨i, rfl⟩ γ) (fitRight N x hx _ ⟨i, rfl⟩ γ)).trans_le
        ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (room N).le))
    refine ((left N x hx).union (right N x hx)).trans (.padded ?_ (fun _ _ _ => rfl) fun γ => zero N (x γ))
    exact (Steps.array (fun i _ => .op op (.inl ⟨i, rfl⟩) (.inr ⟨i, rfl⟩) (Nat.zero_lt_of_lt (room N)) (fits i))
      (((fitLeft N x hx).union (fitRight N x hx)).mono (room N).le)).2

/-- Compute the keys, the values and the queries, and join them by sorting. -/
theorem join (hm : Grows m a) (hK : HasCircuits a K) (hV : HasCircuits a V) (hQ : HasCircuits a Q) :
    HasCircuits a fun N x => Words.join (m N) (K N x) (V N x) (Q N x) where
  length := ⟨m, hm, fun _ _ _ h => ite_eq_right (by omega)⟩
  bounded B poly := by
    obtain ⟨B', poly, le⟩ := hV.bounded B poly
    refine ⟨_, hm.poly.mul poly, fun N x hx i => ?_⟩
    unfold Words.join Words.take
    split
    · exact (Finset.sum_le_sum (g := fun _ => B' N) fun k _ => by split <;> simp [le N x hx]).trans (by simp)
    · exact Nat.zero_le _
  gates B poly := by
    obtain ⟨s₁, _, keys⟩ := hK.gates B poly
    obtain ⟨s₂, _, values⟩ := hV.gates B poly
    obtain ⟨s₃, _, queries⟩ := hQ.gates B poly
    obtain ⟨w₁, _, fit₁⟩ := hK.width poly
    obtain ⟨w₂, _, fit₂⟩ := hV.width poly
    obtain ⟨w₃, _, fit₃⟩ := hQ.width poly
    obtain ⟨r, _, _, room⟩ := exists_sorting_length hm
    refine ⟨fun N => s₁ N + s₂ N + s₃ N +
        17 * sortSteps (m N + m N) (r N) * stepSize (2 * (w₁ N + w₂ N + w₃ N) + 3 * r N + 1),
      .infer, fun N _ x hx => (((keys N x hx).union (values N x hx)).union (queries N x hx)).trans (.take ?_)⟩
    have fit := ((fit₁ N x hx).union (fit₂ N x hx)).union (fit₃ N x hx)
    exact (Steps.join (key := fun γ => K N (x γ)) (value := fun γ => V N (x γ)) (query := fun γ => Q N (x γ))
      (fun i => .inl (.inl ⟨i, rfl⟩)) (fun i => .inl (.inr ⟨i, rfl⟩)) (fun i => .inr ⟨i, rfl⟩) fit (room N) le_rfl
      (fit.mono (by omega))).2

/-- Copies of the circuit, side by side. -/
theorem batch (hm : Grows m a) (hF : HasCircuits b F) : HasCircuits (a + b) fun N => Words.batch (m N) (F N) where
  length := by
    obtain ⟨l, _, zero⟩ := hF.length
    refine ⟨fun N => m N * l N, .infer, fun N x i h => ite_eq_left_iff.2 fun pos => zero _ _ _ ?_⟩
    rwa [Nat.le_div_iff_mul_le (by omega), mul_comm]
  bounded B poly := by
    obtain ⟨B', poly, le⟩ := hF.bounded B poly
    refine ⟨B', poly, fun N x hx i => ?_⟩
    unfold Words.batch
    split
    · exact Nat.zero_le _
    · exact le N _ (fun _ => hx _) _
  gates B poly := by
    obtain ⟨s, _, one⟩ := hF.gates B poly
    refine ⟨fun N => m N * s N, .infer, fun N _ x hx => ?_⟩
    by_cases empty : m N = 0
    · exact .of_const fun _ ⟨_, h⟩ => ⟨0, h ▸ funext fun _ => ite_eq_left empty⟩
    refine (Yields.iUnion fun j _ => (one N (fun γ l => x γ (l * m N + j)) fun γ _ => hx γ _).from_more
      (A' := allEntries x) fun _ ⟨_, h⟩ => ⟨_, h⟩).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k % m N, Nat.mod_lt _ (by omega), k / m N, funext fun _ => (ite_eq_right empty).symm⟩

/-- Copies of the circuit, one after another. One width serves for all the rounds, since the numbers stay short. -/
theorem iterate (hm : Grows m 0) (hF : HasCircuits a F) (hG : HasCircuits a G) (short : Poly B)
    (stays : ∀ N x i, G N x i ≤ max (x i) (B N)) : HasCircuits a fun N x => (G N)^[m N] (F N x) := by
  have bounded (B₀) (poly : Poly B₀) :
      ∃ B', Poly B' ∧ ∀ N (x : Words), (∀ i, x i ≤ B₀ N) → ∀ k i, (G N)^[k] (F N x) i ≤ B' N := by
    obtain ⟨B₁, poly, le⟩ := hF.bounded B₀ poly
    refine ⟨_, poly.add short, fun N x hx k i => ?_⟩
    induction k with
    | zero => exact (le N x hx i).trans (Nat.le_add_right ..)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (stays ..).trans (max_le ih (Nat.le_add_left ..))
  refine ⟨?_, fun B₀ poly => (bounded B₀ poly).imp fun _ h => ⟨h.1, fun N x hx => h.2 N x hx _⟩, fun B₀ poly => ?_⟩
  · obtain ⟨m₁, _, zero₁⟩ := hF.length
    obtain ⟨m₂, _, zero₂⟩ := hG.length
    refine ⟨fun N => m₁ N + m₂ N, .infer, fun N x i (h : m₁ N + m₂ N ≤ i) => ?_⟩
    cases m N with
    | zero => exact zero₁ N x i (by omega)
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact zero₂ N _ i (by omega)
  · obtain ⟨s, _, start⟩ := hF.gates B₀ poly
    obtain ⟨B', poly, le⟩ := bounded B₀ poly
    obtain ⟨t, _, step⟩ := hG.gates B' poly
    refine ⟨fun N => s N + m N * t N, .infer, fun N _ x hx => ?_⟩
    dsimp only
    induction m N with
    | zero => exact (start N x hx).mono (Nat.le_add_right ..)
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact (ih.trans (step N _ fun γ => le N _ (hx γ) k)).mono (le_of_eq (by ring))

end HasCircuits
end MerklePuzzles.Circuits
