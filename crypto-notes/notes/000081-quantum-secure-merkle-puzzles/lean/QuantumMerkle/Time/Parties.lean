import QuantumMerkle.Statements
import QuantumMerkle.Time.Protocol

/-!
# The queries and the running time of the parties

Part (a) of Theorems 3.3 and 6.1, and the same for a protocol that is chosen to fit a budget. In each case the programs are
given one or two numbers, from which they compute `m` and `t`.

The paper's argument is in `Wagner` (sorting lists all solutions), `Puzzles` (`Make` and `Solve`) and `Protocol` (Alice and
Bob). `Sieve` and `Field` supply the field, and the other files of this folder turn the procedures into machines.
-/

noncomputable section
namespace QuantumMerkle
open Complexity.WordRAM Time

namespace Time
variable {ι : Type} {parameters : ι → List ℕ} {p : ι → Size}

/-- A fixed number of parameters, of polynomial size, from which `m` and `t` are quick to compute. -/
structure Determines (parameters : ι → List ℕ) (p : ι → Size) : Prop where
  length : ∃ r, ∀ i, (parameters i).length = r
  m : Quick fun z : Extended parameters => 2 ^ (p z.val).ℓ
  t : Quick fun z : Extended parameters => (p z.val).t
  le_scale : ∀ i, (p i).total ≤ scale (parameters i) ^ 2
  le_total : ∀ i, ∀ v ∈ parameters i, v ≤ (p i).total ^ 4

theorem quick_parameter (j : ℕ) : Quick fun z : Extended parameters => (parameters z.val ++ z.rest)[j]?.getD 0 :=
  Extended.quick Fast.self (.const j)

theorem Determines.input (h : Determines parameters p) : letI := Stored.comap p; Input p parameters := by
  let _ := Stored.comap p
  obtain ⟨r, length⟩ := h.length
  have total : Quick Size.total := Known.self.t.mulNat Known.self.m
  exact {
    known := ⟨Fast.self.same⟩
    parse := .pair (fast_size h.m h.t).same ((Fast.const r).congr fun _ => length _)
    length_le := ⟨_, .of_few (.const r) Size.total_pos, fun i => (length i).le⟩
    le_scale := h.le_scale
    scale_le := ⟨_, (total.powConst 4).addNat (.const r), fun i => scale_le_iff.2
      ⟨(length i).trans_le (Nat.le_add_left ..), fun v mem => (h.le_total i v mem).trans (Nat.le_add_right ..)⟩⟩ }

theorem Determines.exists_programs (h : Determines parameters p) : ∃ (π : Programs) (C : ℕ), ∀ i,
    π.RunInBits (parameters i) ((p i).setup.protocol.copies (p i).t) (queryCount (p i).ℓ (p i).t)
      ((p i).total * (p i).total.log2 ^ C) := by
  let _ := Stored.comap p
  have count (ℓ t) : queryCount ℓ t = t * (3 * leaves ℓ ^ 2 * 2 ^ ℓ) := by unfold queryCount; ring
  simp only [count]
  exact efficient_protocol.copies.exists_programs .refl h.input

theorem Size.le_total_pow (p : Size) {v : ℕ} (le : v ≤ p.total) : v ≤ p.total ^ 4 := le.trans (Nat.le_self_pow (by omega) _)

/-- The size of the protocol with one copy. -/
abbrev Size.single (ℓ : {ℓ // 12 ≤ ℓ}) : Size := ⟨ℓ, 1, ℓ.2, le_rfl⟩

theorem determines_single : Determines (fun ℓ => [2 ^ ℓ.1]) Size.single where
  length := ⟨1, fun _ => rfl⟩
  m := quick_parameter 0
  t := .const 1
  le_scale _ := (one_mul _).trans_le ((le_scale (.head _)).trans (Nat.le_self_pow (by omega) _))
  le_total ℓ := List.forall_mem_singleton.2 (Size.le_total_pow _ (Size.single ℓ).le_total)

end Time

/-- **Theorem 3.3(a).** -/
theorem construction_cost : ConstructionCost := by
  let _ := Stored.comap Size.single
  obtain ⟨π, C, run⟩ := efficient_protocol.exists_programs (.of_le Size.le_total) determines_single.input
  refine ⟨π, C, fun ℓ large => ⟨(Size.single ⟨ℓ, large⟩).setup, ?_⟩⟩
  simpa only [Size.total, one_mul, Nat.log2_two_pow] using run ⟨ℓ, large⟩

/-- **Theorem 6.1(a).** -/
theorem copies_cost : CopiesCost := by
  have determines : Determines (fun p : Size => [2 ^ p.ℓ, p.t]) fun p => p :=
    { length := ⟨2, fun _ => rfl⟩
      m := quick_parameter 0
      t := quick_parameter 1
      le_scale := fun _ => (Nat.mul_le_mul (le_scale (by simp)) (le_scale (by simp))).trans_eq (sq _).symm
      le_total := fun p => List.forall_mem_cons.2 ⟨p.le_total_pow p.le_total,
        List.forall_mem_singleton.2 (p.le_total_pow (Nat.le_mul_of_pos_right _ p.ℓ.two_pow_pos))⟩ }
  obtain ⟨π, C, run⟩ := determines.exists_programs
  exact ⟨π, C, fun ℓ large t pos => ⟨_, run ⟨ℓ, t, large, pos⟩⟩⟩

/-! ## Within a budget -/

/-- Given the parameters, the programs carry out the largest protocol with `t` copies that fits a budget of `n` queries. -/
def Programs.RunWithin (π : Programs) (C : ℕ) (parameters : List ℕ) (n t : ℕ) : Prop :=
  12 ≤ labelBits n t → ∃ S : Setup (labelBits n t), π.RunInBits parameters (S.protocol.copies t) n (n * n.log2 ^ C)

/-- The budget lies between `t m` and a power of it. -/
theorem Time.Size.total_le_budget {n : ℕ} (p : Size) (eq : p.ℓ = labelBits n p.t) : p.total ≤ n ∧ n ≤ p.total ^ 4 := by
  have large := p.large
  have lower (ℓ) : p.t * 2 ^ ℓ ≤ queryCount ℓ p.t :=
    Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity)))
  refine ⟨(lower _).trans (eq ▸ queryCount_labelBits_le (eq ▸ large)), ?_⟩
  have next : n ≤ queryCount (p.ℓ + 1) p.t := by
    by_contra fits
    have log : p.ℓ + 1 ≤ n.log2 :=
      (Nat.le_log2 (by omega)).2 (((Nat.le_mul_of_pos_left _ p.pos).trans (lower _)).trans (by omega))
    have : p.ℓ + 1 ≤ labelBits n p.t := Nat.le_findGreatest log (by omega)
    omega
  have twelve : 12 ≤ p.total := large.trans (Nat.lt_two_pow_self.le.trans p.le_total)
  calc n ≤ 3 * p.t * 2 ^ (p.ℓ + 1) * 2 ^ (p.ℓ + 1) :=
        next.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (leaves_sq_le (by omega))))
    _ = 12 * 2 ^ p.ℓ * p.total * 1 := by rw [Size.total]; ring
    _ ≤ p.total * p.total * p.total * p.total :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul twelve p.le_total)) p.total_pos
    _ = p.total ^ 4 := by ring

/-- The programs need only be able to compute the budget and the number of copies. -/
theorem Time.exists_programs_within {ι : Type} (n t : ι → ℕ) (others : ι → List ℕ) (r : ℕ)
    (length : ∀ i, (others i).length = r) (le : ∀ i, ∀ v ∈ others i, v ≤ t i)
    (ht : Quick fun z : Extended (fun i => n i :: others i) => t z.val) :
    ∃ (π : Programs) (C : ℕ), ∀ i, 1 ≤ t i → π.RunWithin C (n i :: others i) (n i) (t i) := by
  let Large := {i // 12 ≤ labelBits (n i) (t i) ∧ 1 ≤ t i}
  let p (i : Large) : Size := ⟨_, _, i.2.1, i.2.2⟩
  have budget (i : Large) := (p i).total_le_budget (n := n i.1) rfl
  replace ht :=
    quick_comp ht (φ := fun z : Extended fun i : Large => n i.1 :: others i.1 => ⟨z.val.1, z.rest⟩) Fast.self.same
  have determines : Determines (fun i : Large => n i.1 :: others i.1) p :=
    { length := ⟨r + 1, by simp [length]⟩
      m := quick_two_pow_labelBits (quick_parameter 0) ht
      t := ht
      le_scale := fun i => (budget i).1.trans ((le_scale (.head _)).trans (Nat.le_self_pow (by omega) _))
      le_total := fun i => List.forall_mem_cons.2 ⟨(budget i).2, fun v mem =>
        (p i).le_total_pow ((le _ v mem).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))⟩ }
  obtain ⟨π, C, run⟩ := determines.exists_programs
  refine ⟨π, C, fun i pos large => ⟨(p ⟨i, large, pos⟩).setup, ?_⟩⟩
  obtain ⟨L, query, first, memory, second, run⟩ := run ⟨i, large, pos⟩
  have total := (budget ⟨i, large, pos⟩).1
  exact ⟨L, query, first, memory, second,
    run.mono (queryCount_labelBits_le large) (Nat.mul_le_mul total (Nat.pow_le_pow_left (Complexity.log2_mono total) C))⟩

theorem exists_programs_one : ∃ (π : Programs) (C : ℕ), ∀ n, π.RunWithin C [n] n 1 :=
  let ⟨π, C, run⟩ := exists_programs_within (fun n => n) (fun _ => 1) (fun _ => []) 0 (fun _ => rfl) nofun (.const 1)
  ⟨π, C, fun n => run n le_rfl⟩

theorem exists_programs_any : ∃ (π : Programs) (C : ℕ), ∀ n, ∀ t ≥ 1, π.RunWithin C [n, t] n t :=
  let ⟨π, C, run⟩ :=
    exists_programs_within Prod.fst Prod.snd (fun i => [i.2]) 1 (fun _ => rfl) (by simp) (quick_parameter 1)
  ⟨π, C, fun n t => run (n, t)⟩

theorem exists_programs_log_sq : ∃ (π : Programs) (C : ℕ), ∀ n, π.RunWithin C [n] n ((n.log2 + 1) ^ 2) :=
  let ⟨π, C, run⟩ := exists_programs_within (fun n => n) (fun n => (n.log2 + 1) ^ 2) (fun _ => []) 0 (fun _ => rfl) nofun
    (((quick_parameter 0).log2.addNat (.const 1)).powConst 2)
  ⟨π, C, fun n => run n (Nat.pow_pos (Nat.succ_pos _))⟩

end QuantumMerkle
