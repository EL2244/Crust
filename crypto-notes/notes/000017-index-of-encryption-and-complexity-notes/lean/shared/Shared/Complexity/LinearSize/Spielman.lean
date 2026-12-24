import Shared.Complexity.LinearSize.Encoder
import Shared.Complexity.LinearSize.Expanders
import Shared.Complexity.LinearSize.InnerCode
import Shared.Complexity.LinearSize.Tanner

/-!
# Good codes with circuits of linear size

This is Spielman's theorem ("Linear-time encodable and decodable error-correcting codes", 1996), without the decoder. Checks at
the vertices of an expander keep the weight of every light string (`Tanner`), and a recursion turns such checks into a code
(`Encoder`). The encoder works in place, so its transpose is just as cheap (`XorProgram`).
-/

noncomputable section
namespace Complexity
open Finset Matrix XorProgram Spielman

theorem hammingNorm_prod {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι × κ → F2) :
    hammingNorm x = ∑ i, hammingNorm fun j => x (i, j) := by
  simp only [hammingNorm_eq_sum, Fintype.sum_prod_type]

/-- Sparse checks that keep the weight of light strings are written in polynomial time. -/
theorem Spielman.exists_checks : ∃ b > 0, ∃ checks : ∀ v, Fin (b * v) → List (Fin (2 * (b * v))), PTime enc checks ∧
    (∀ v r, (checks v r).length ≤ 2 * b) ∧ ∀ v, KeepsWeight (checks v) (2 * v) := by
  obtain ⟨s, d, large, degree, π, hπ, expander⟩ : ∃ s d, 2048 ≤ s ∧ d = 128 * s ∧ ∃ π : ∀ v, Fin d → Equiv.Perm (Fin v),
      (PTime enc fun v i u => (π v i).symm u) ∧ ∀ v, SpansFewEdges (π v) 512 := by
    obtain ⟨d, pos, expanders⟩ := exists_ptime_expander 512
    obtain ⟨r, hr⟩ : ∃ r, r = 128 * 2048 := ⟨_, rfl⟩
    obtain ⟨π, -, hπ⟩ := expanders r (Listed.fin (PTime.self (α := ℕ)))
    exact ⟨d * 2048, r * d, by omega, by rw [hr]; omega, π, hπ⟩
  obtain ⟨M, doubles⟩ := exists_doubling_matrix (Fin d) ((Fintype.card_fin d).trans degree)
  -- Number the edges, and the checks on the two sides.
  obtain ⟨edge, hEdge⟩ := Listed.exists_equiv (e := enc) (ι := fun v : ℕ => Fin d × Fin v)
    (κ := fun v => Fin (2 * (64 * s * v))) (by ptime) (by ptime) fun v => by simp [degree]; ring
  obtain ⟨check, hCheck⟩ := Listed.exists_equiv (e := enc) (ι := fun v : ℕ => Fin (64 * s * v))
    (κ := fun v => Bool × Fin v × Fin (32 * s)) (by ptime) (by ptime) fun v => by simp; ring
  obtain ⟨support, sum_support, sparse⟩ : ∃ support : Fin (32 * s) → List (Fin d),
      (∀ r z, ((support r).map z).sum = (M *ᵥ z) r) ∧ ∀ r, (support r).length ≤ d := by
    refine ⟨fun r => sorted {i | M r i ≠ 0}, fun r z => ?_, fun r => ?_⟩
    · rw [sum_map_sorted, sum_filter]
      exact sum_congr rfl fun i _ => by obtain h | h := F2.eq_zero_or_one (M r i) <;> simp [h]
    · rw [length_sorted]
      exact (card_le_univ _).trans_eq (Fintype.card_fin d)
  let rows (v) (c : Bool × Fin v × Fin (32 * s)) :=
    (support c.2.2).map fun i => edge v (i, bif c.1 then (π v i).symm c.2.1 else c.2.1)
  refine ⟨64 * s, by omega, fun v r => rows v (check v r), ?_, fun v r => ?_, fun v x light => ?_⟩
  · have hSupport : PTime (enc : ℕ → Tree) fun _ => support := .const _
    have written (back : ∀ v, Fin d → Fin v → Fin v) (hBack : PTime enc back) : PTime enc fun v r =>
        (support (check v r).2.2).map fun i =>
          edge v (i, bif (check v r).1 then back v i (check v r).2.1 else (check v r).2.1) := by ptime
    exact written _ hπ
  · exact (List.length_map _).trans_le ((sparse _).trans (by omega))
  · rw [← hammingNorm_comp_equiv (edge v) x] at light ⊢
    refine (Tanner.hammingNorm_le_checks _ (expander v) ((Fintype.card_fin d).trans degree) large doubles
      (by simpa using light)).trans_eq (.trans ?_ (hammingNorm_comp_equiv (check v) (parities (rows v) x)).symm)
    rw [hammingNorm_prod, Fintype.sum_bool, hammingNorm_prod, hammingNorm_prod, add_comm]
    simp only [parities, rows, List.map_map, sum_support]
    rfl

/-- A string, followed by zeros. -/
private def padded {ℓ : ℕ} (x : Fin ℓ → F2) (j : ℕ) : F2 := if h : j < ℓ then x ⟨j, h⟩ else 0

/-- The linear map that pads its input with zeros and runs a program, and its transpose, have circuits as small as the program. -/
private theorem exists_matrix_of_program {α : Type} {e : α → Tree} {ℓ k : α → ℕ} {p : ∀ a, XorProgram (Fin (k a))}
    (hℓ : PTime e ℓ) (hk : PTime e k) (hp : PTime e p) (le : ∀ a, ℓ a ≤ k a) :
    ∃ G : ∀ a, Matrix (Fin (ℓ a)) (Fin (k a)) F2, (∀ a x, x ᵥ* G a = run (p a) fun j => padded x j.val) ∧
      UCirc e (fun a (x : Fin (ℓ a) → F2) => x ᵥ* G a) (fun a => (p a).length) ∧
      UCirc e (fun a (y : Fin (k a) → F2) => G a *ᵥ y) fun a => (p a).length := by
  have adjoint (a) (x : Fin (ℓ a) → F2) (y) :
      run (p a) (fun j => padded x j.val) ⬝ᵥ y = x ⬝ᵥ fun i => run (p a).transpose y (i.castLE (le a)) := by
    rw [run_dotProduct, eq_comm, dotProduct, dotProduct]
    refine Fintype.sum_of_injective _ (Fin.castLE_injective (le a)) _ _ (fun j outside => ?_) fun i => by simp [padded]
    have beyond : ¬j.val < ℓ a := fun lt => outside ⟨⟨j, lt⟩, rfl⟩
    simp only [padded, dite_eq_right beyond, zero_mul]
  let G (a) : Matrix (Fin (ℓ a)) (Fin (k a)) F2 := .of fun i => run (p a) fun j => padded (Pi.single i 1) j.val
  have backward (a y) : G a *ᵥ y = fun i => run (p a).transpose y (i.castLE (le a)) :=
    funext fun i => (adjoint a (Pi.single i 1) y).trans (by simp)
  have forward (a x) : x ᵥ* G a = run (p a) fun j => padded x j.val := funext fun j => by
    have same := adjoint a x (Pi.single j 1)
    rw [← backward, dotProduct_mulVec] at same
    simpa using same.symm
  have pad : UProj e fun a (x : Fin (ℓ a) → F2) (j : Fin (k a)) => padded x j.val := by unfold padded; ptime [UProj.zero]
  have cut : UProj e fun a (y : Fin (k a) → F2) (i : Fin (ℓ a)) => y (i.castLE (le a)) := by ptime
  have transposed : PTime e fun a => (p a).transpose := by unfold XorProgram.transpose; ptime
  exact ⟨G, forward, ((uCirc_run (.fin hk) hp).comp_proj pad).congr forward,
    ((cut.comp_circ (uCirc_run (.fin hk) transposed)).congr backward).mono (by simp [XorProgram.transpose])⟩

/-- An encoder of linear length for strings of at most `d` bits, with distance `d`. -/
private theorem exists_encoder : ∃ C > 0, ∃ p : ℕ → XorProgram ℕ, PTime enc p ∧ ∀ d, 0 < d → (p d).length ≤ C * d ∧
    (∀ op ∈ p d, op.1 < C * d ∧ op.2 < C * d) ∧
    ∀ ℓ ≤ d, ∀ x : Fin ℓ → F2, x ≠ 0 → ∀ k, C * d ≤ k → d ≤ weight (run (p d) (padded x)) 0 k := by
  obtain ⟨b, pos, checks, hChecks, sparse, keeps⟩ := exists_checks
  obtain ⟨i, hi, bound, enough, small⟩ : ∃ i : ℕ → ℕ, PTime enc i ∧ (PBound enc fun d => 2 ^ i d) ∧ (∀ d, d ≤ 2 ^ i d) ∧
      ∀ d, 0 < d → 2 ^ i d ≤ 2 * d := by
    have small (d) (pos : 0 < d) : 2 ^ (Nat.log 2 d + 1) ≤ 2 * d := by have := Nat.pow_log_le_self 2 pos.ne'; omega
    refine ⟨fun d => Nat.log 2 d + 1, by ptime, ?_, fun d => (Nat.lt_pow_succ_log_self one_lt_two d).le, small⟩
    refine (show PTime enc fun d : ℕ => 2 * d + 2 by ptime).pbound.of_le fun d => ?_
    obtain rfl | pos := d.eq_zero_or_pos
    exacts [by simp, (small d pos).trans (Nat.le_add_right _ _)]
  refine ⟨(6 * b + 4) * b * 2, by positivity, fun d => encoder checks (2 * (b * 2 ^ i d)) (i d), ?_, fun d d_pos => ?_⟩
  · have hScales : PTime enc fun d => scales (i d) := PTime.reverse <| .ofFn (f := fun d (j : Fin (i d)) => 2 ^ j.val) hi <|
      .powNat (.const 2) (PTime.var (ι := fun d => Fin (i d))).finVal
        ((bound.pull _ ptree_ext).of_le fun p => Nat.pow_le_pow_right two_pos p.2.2.le)
    have hAppend : PTime enc fun q : ℕ × ℕ => appendParities (checks q.1) q.2 := by
      have := hChecks.pull (e' := enc) (fun q : ℕ × ℕ => q.1) PTree.self.fst
      unfold appendParities
      ptime
    exact .append (.flatMap hScales (hAppend.pull (fun p : Σ _ : ℕ, ℕ => (p.2, 2 * (b * 2 ^ i p.1) - 4 * (b * p.2)))
        (show PTime _ _ by ptime)))
      (.flatMap hScales.reverse (hAppend.pull (fun p : Σ _ : ℕ, ℕ => (2 * p.2, 2 * (b * 2 ^ i p.1) - 2 * (b * p.2)))
        (show PTime _ _ by ptime)))
  have room : 3 * (2 * b) * (b * 2 ^ i d) + 4 * (b * 2 ^ i d) ≤ (6 * b + 4) * b * 2 * d :=
    calc _ = (6 * b + 4) * b * 2 ^ i d := by ring
      _ ≤ (6 * b + 4) * b * (2 * d) := Nat.mul_le_mul_left _ (small d d_pos)
      _ = _ := by ring
  refine ⟨(length_encoder checks _ sparse _).trans (by omega), fun op mem => ?_, fun ℓ short x nonzero k long => ?_⟩
  · have := mem_encoder checks _ _ le_rfl mem
    omega
  obtain ⟨spare, size⟩ := Nat.exists_eq_add_of_le (short.trans ((enough d).trans (Nat.le_mul_of_pos_left _ pos)))
  obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le (show 4 * (b * 2 ^ i d) ≤ k by omega)
  obtain ⟨_, rfl, -, -, distance⟩ := run_encoder checks (2 * (b * 2 ^ i d)) keeps (i d) (o := 0) (x := padded x) rfl
    (zero_add _) fun j beyond => dite_eq_right (by omega)
  rw [weight_add]
  refine (enough d).trans ((distance ?_).trans (Nat.le_add_right _ _))
  rw [size, weight_add]
  exact Nat.add_pos_left (hammingNorm_pos_iff.2 (by simpa [padded] using nonzero)) _

/-- **Spielman's codes.** There are linear codes of dimension `ℓ`, any distance `d ≥ ℓ` and any length `k ≥ C d`, such that the
encoder and its transpose have circuits of `C d` gates that are written in polynomial time. -/
theorem exists_linearSize_code : ∃ C > 0, ∀ ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃ℓ d k : α → ℕ⦄, PTime e ℓ → PTime e d → PTime e k →
    (∀ a, 0 < d a ∧ ℓ a ≤ d a ∧ C * d a ≤ k a) → ∃ G : ∀ a, Matrix (Fin (ℓ a)) (Fin (k a)) F2,
      UCirc e (fun a (x : Fin (ℓ a) → F2) => x ᵥ* G a) (fun a => C * d a) ∧
      UCirc e (fun a (y : Fin (k a) → F2) => G a *ᵥ y) (fun a => C * d a) ∧
      ∀ a x, x ≠ 0 → d a ≤ hammingNorm (x ᵥ* G a) := by
  obtain ⟨C, pos, p, hp, good⟩ := exists_encoder
  refine ⟨C, pos, fun α e ℓ d k hℓ hd hk sizes => ?_⟩
  choose d_pos short long using sizes
  have d_le (a) : d a ≤ k a := (Nat.le_mul_of_pos_left _ pos).trans (long a)
  let place (a) (j : ℕ) : Fin (k a) := ⟨j % k a, Nat.mod_lt _ ((d_pos a).trans_le (d_le a))⟩
  let q (a) : XorProgram (Fin (k a)) := (p (d a)).map fun op => (place a op.1, place a op.2)
  have hq : PTime e q := by
    have := hp.pull d hd
    unfold q place
    ptime
  have same (a) : (q a).map (Prod.map Fin.val Fin.val) = p (d a) := by
    refine List.map_map.trans ((List.map_congr_left fun op mem => ?_).trans (List.map_id _))
    obtain ⟨source, target⟩ := (good _ (d_pos a)).2.1 op mem
    exact Prod.ext (Nat.mod_eq_of_lt (source.trans_le (long a))) (Nat.mod_eq_of_lt (target.trans_le (long a)))
  have length (a) : (q a).length ≤ C * d a := (List.length_map _).trans_le (good _ (d_pos a)).1
  obtain ⟨G, encodes, encoder, transposed⟩ := exists_matrix_of_program hℓ hk hq fun a => (short a).trans (d_le a)
  refine ⟨G, encoder.mono length, transposed.mono length, fun a x nonzero => ?_⟩
  refine ((good _ (d_pos a)).2.2 _ (short a) x nonzero _ (long a)).trans_eq (congrArg hammingNorm ?_)
  simp only [zero_add]
  rw [encodes, ← same]
  exact run_map Fin.val_injective (q a) (padded x)

end Complexity
