import LogDepthKeys.Affine.Consequences
import LogDepthKeys.Programs.LinearSystems
import Shared.Probability.Basic

/-!
# Two properties of encoded messages (Corollary 7.9)

For the reduction, the encoded conversation is affine in the first plain message. For the last stage, the content of the
last message is the solution of one linear system, so that each of its bits can be laid out as a matrix.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Matrix Function

variable {ι : Type} [Fintype ι] {M size : ℕ} {depth : ℝ} {x x' : ℕ → AffineInput ι}

theorem plain_congr {n : ℕ} (h : ∀ j < n, x j = x' j) : plain x n = plain x' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [plain, plain, h n n.lt_succ_self, ih fun j hj => h j (by omega)]

/-- The inputs `x`, with `v` added to the vector of the first sender. -/
def addToFirst (v : ι → F2) (x : ℕ → AffineInput ι) (j : ℕ) : AffineInput ι := if j = 0 then (0, v) + x j else x j

namespace AffineEncoding

/-- **Corollary 7.9 (b).** For fixed coins and fixed later inputs, each bit is affine in the first plain message. -/
theorem affine_in_first (E : AffineEncoding ι M) (x : ℕ → AffineInput ι) (r : Fin M → Str E.coins)
    (b : Fin M × Fin E.length) :
    ∃ L : (ι → F2) →ₗ[F2] F2, ∀ v, E.send (addToFirst v x) r b = L v + E.send x r b := by
  obtain ⟨α, β, b', earlier | rfl, label⟩ := E.is_label b
  · obtain ⟨L, hL⟩ := affine_in_first E x r b'
    refine ⟨α (x b.1, r b.1) • L, fun v => ?_⟩
    rw [label, label, hL, addToFirst, ite_eq_right (Nat.ne_zero_of_lt earlier), LinearMap.smul_apply, smul_eq_mul]
    ring
  simp only [label, addToFirst, LinearMap.zero_apply, zero_mul, zero_add]
  split_ifs
  · exact ⟨β ∘ₗ .inl _ _ _ ∘ₗ .inr _ _ _, fun v => by simp [← map_add]⟩
  · exact ⟨0, fun v => (zero_add _).symm⟩
termination_by b.1.val

/-- The last encoded message is the image of its content and some masks under a public matrix `Φ`. Every preimage has
the same content, since it describes an execution with the same encoded messages. -/
theorem exists_system (E : AffineEncoding ι (M + 1)) (hE : E.Decodable size depth) :
    ∃ Φ : (Fin (M + 1) × Fin E.length → F2) → Matrix (Fin E.length) (ι ⊕ Fin E.coins) F2,
      (∀ b k, HasDepth (coords _) 1 (Φ · b k)) ∧ ∀ x r,
        (∃ v, Φ (E.send x r) *ᵥ v = fun b => E.send x r (Fin.last M, b)) ∧
        ∀ v, (Φ (E.send x r) *ᵥ v = fun b => E.send x r (Fin.last M, b)) → ∀ i, v (.inl i) = plain x (M + 1) i := by
  classical
  choose α β source earlier label using fun b => E.is_label (Fin.last M, b)
  -- The sender's input and coins, if its matrix is zero.
  let input : (ι ⊕ Fin E.coins → F2) →ₗ[F2] AffineInput ι × Str E.coins :=
    (LinearMap.prod 0 (.funLeft F2 F2 .inl)).prod (.funLeft F2 F2 .inr)
  let Φ (y : _ → F2) := LinearMap.toMatrix' (.pi fun b => (y (source b) • α b + β b) ∘ₗ input)
  have last {x r v y} (hv : (x M, r (Fin.last M)) = input v) (hy : ∀ b, b.1 < Fin.last M → E.send x r b = y b) :
      Φ y *ᵥ v = fun b => E.send x r (Fin.last M, b) := by
    funext b
    rw [LinearMap.toMatrix'_mulVec, label, Fin.val_last, hv]
    obtain h | h := earlier b
    · simp [hy _ h, mul_comm]
    · simp [h]
  refine ⟨Φ, fun b k => ?_, fun x r => ⟨?_, fun v hv i => ?_⟩⟩
  · exact (HasDepth.gate (fun y c => y * α b (input (Pi.single k 1)) + c) (.coord (source b))
      (.const (β b (input (Pi.single k 1))))).congr fun y => by simp [Φ]
  · -- There is a solution: by privacy, the same messages could have been sent with the matrix zero.
    have hidden := E.hides x (update x M (0, plain x (M + 1))) fun j hj => by
      obtain hj | rfl := hj.lt_or_eq
      · exact plain_congr fun i hi => (update_of_ne (by omega) _ _).symm
      · simp [plain]
    obtain ⟨r', same⟩ := mem_support_law.1 (hidden ▸ mem_support_law.2 ⟨r, rfl⟩)
    rw [← same]
    exact ⟨Sum.elim (plain x (M + 1)) (r' (Fin.last M)), last (by rw [update_self]; rfl) fun _ _ => rfl⟩
  · -- Every solution describes an execution with the same encoded messages, and these can be decoded.
    have before (b : _ × _) (hb : b.1 < Fin.last M) :
        E.send (update x M (input v).1) (update r (Fin.last M) (input v).2) b = E.send x r b :=
      E.send_congr b fun j hj => by
        rw [update_of_ne (Fin.val_lt_last (hj.trans_lt hb).ne).ne, update_of_ne (hj.trans_lt hb).ne]
    have same : E.send (update x M (input v).1) (update r (Fin.last M) (input v).2) = E.send x r := by
      funext ⟨j, b⟩
      obtain hj | rfl := j.le_last.lt_or_eq
      exacts [before _ hj, congrFun ((last (by simp only [update_self]) before).symm.trans hv) b]
    obtain ⟨decode, -, right⟩ := hE (M + 1) le_rfl i
    rw [← right x r, ← same, right]
    simp [plain, input]

/-- **Corollary 7.9 (c).** Each bit of the last plain message is the value of a program in the encoded messages. -/
theorem hasProgram_plain : ∃ C : ℕ, ∀ (ι : Type) [Fintype ι] (M n size : ℕ) (depth : ℝ) (E : AffineEncoding ι M),
    E.Decodable size depth → 1 ≤ n → E.length ≤ 2 ^ n → Fintype.card ι + E.coins ≤ 2 ^ n → ∀ i,
      HasProgram (bitsOf (uncurry E.send)) (2 ^ (C * n + 1)) fun s => plain s.1 M i := by
  obtain ⟨C, solve⟩ := exists_solution_hasProgram
  refine ⟨C, fun ι _ M n size depth E hE hn rows columns i => ?_⟩
  obtain _ | M := M
  · exact .const 0
  obtain ⟨Φ, entries, system⟩ := E.exists_system hE
  obtain ⟨v, programs, solves⟩ := solve _ _ _ {f | HasDepth (bitsOf (uncurry E.send)) 1 f} n (Φ ∘ uncurry E.send)
    (fun s b => uncurry E.send s (Fin.last M, b)) hn (by simpa using rows) (by simpa using columns)
    (fun b k => (entries b k).apply (e := 0) (.bit _)) fun _ => HasDepth.bit _ _
  exact ((programs (.inl i)).trans fun _ => HasDepth.hasProgram).congr fun s =>
    ((system s.1 s.2).2 _ (solves s (system s.1 s.2).1) i).symm

end AffineEncoding

end LogDepthKeys
