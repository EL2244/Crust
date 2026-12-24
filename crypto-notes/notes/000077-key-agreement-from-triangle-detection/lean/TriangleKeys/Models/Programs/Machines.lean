import TriangleKeys.Models.Programs.Formulas
import Shared.Complexity.WordRAM.Fast.Subroutine

/-!
# Machines as subroutines

The shared library has a calculus for running times on the word RAM: `WordRAM.Samples T μ` says that one program draws from
`μ` in time `Õ(T + 1)`. It can call a given machine as a subroutine, and it compiles back to a machine.
-/

namespace TriangleKeys.Models.Programs
open Complexity WordRAM Filter Shared

/-- An input whose size is at least `n₀`. -/
structure Call (X : ℕ → Type) (n₀ : ℕ) where
  n : ℕ
  large : n₀ ≤ n
  x : X n

variable {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] {a b : ℝ} {n₀ : ℕ} {T : ℕ → ℕ}
  {A : ∀ n, X n → Law (Y n)}

/-- It lies in memory as a machine receives it. -/
noncomputable instance : Stored (Call X n₀) := .comap fun p => p.n :: words p.x

namespace Call
variable {α : Type} [Stored α] {T : α → ℕ} {p : α → Call X n₀}

theorem fast_input (h : Fast T p) : Fast T fun s => (p s).n :: words (p s).x := h.same
theorem fast_size (h : Fast T p) : Fast T fun s => (p s).n := (fast_input h).head (ne := fun _ => List.cons_ne_nil _ _)
theorem fast_words (h : Fast T p) : Fast T fun s => words (p s).x := (fast_input h).tail

theorem fast_mk {n : α → ℕ} {large : ∀ s, n₀ ≤ n s} {x : ∀ s, X (n s)} (size : Fast T n)
    (input : Fast T fun s => words (x s)) : Fast T fun s => Call.mk (n s) (large s) (x s) :=
  (size.cons input).same

theorem fast_indexed (h : Fast T p) (time : ∀ s, length (X (p s).n) ≤ T s) : Fast T fun s => Indexed.mk (p s).n (p s).x :=
  ((fast_size h).pair ((fast_words h).index fun s => (length_words _).trans_le (time s)).snd).same

end Call

/-! ## From machines to the calculus, and back -/

/-- For all `n ≥ n₀`, one program carries out `A n` in time `Õ(T n)`. It sees only how its input is written. -/
structure Runs (n₀ : ℕ) (T : ℕ → ℕ) (A : ∀ n, X n → Law (Y n)) : Prop where
  samples : WordRAM.Samples (fun p : Call X n₀ => T p.n) fun p => (A p.n p.x).map words
  respects : ∀ n ≥ n₀, ∀ x y, words x = words y → (A n x).map words = (A n y).map words

/-- A machine can be called as a subroutine. -/
theorem exists_runs (hX : Sized X a) (h : HasExponent .programs a A) : ∃ T, Grows a T ∧ ∀ᶠ n₀ in atTop, Runs n₀ T A := by
  obtain ⟨T, growth, M, runs⟩ := h
  refine ⟨_, (Grows.floor growth).add ((Grows.of_param hX.param).add (.const 1 hX.param.nonneg)), ?_⟩
  obtain ⟨least, runs⟩ := eventually_atTop.1 runs
  filter_upwards [eventually_ge_atTop least] with n₀ large
  refine ⟨M.samples (Call.fast_input .self) (fun p => by simp [length_words]) fun p => ?_, fun n le x y same => ?_⟩
  · exact (runs p.n (large.trans p.large) p.x).mono (Nat.le_add_right ..)
  · exact (runs n (large.trans le) x).unique (same ▸ runs n (large.trans le) y)

theorem scale_input_le (n : ℕ) (x : X n) : scale (n :: words x) ≤ n + length (X n) + 1 :=
  scale_le_iff.2 ⟨by simp [length_words],
    List.forall_mem_cons.2 ⟨by omega, fun _ mem => by have := words_lt_two x _ mem; omega⟩⟩

/-- A program of the calculus compiles to a machine, which is slower by a power of the word length. -/
theorem hasExponent_of_samples (nonneg : 0 ≤ a) (input : Grows a fun n => length (X n))
    (output : Grows a fun n => length (Y n)) (growth : Grows a T)
    (h : WordRAM.Samples (fun p : Call X n₀ => T p.n) fun p => (A p.n p.x).map words) : HasExponent .programs a A := by
  have total := ((growth.add input).add output).add (.const 1 nonneg)
  obtain ⟨k, polynomial⟩ := polyBounded_iff_le_pow.1 (SoftO.polyBounded total)
  obtain ⟨M, c, runs⟩ := WordRAM.Samples.exists_machine (input := fun p : Call X n₀ => p.n :: words p.x)
    (T := fun p => T p.n + length (X p.n) + length (Y p.n) + 1) (h.mono fun _ => by omega)
    (fun p => by simp only [List.length_cons, length_words]; omega)
    (fun p l mem => by obtain ⟨y, -, rfl⟩ := Law.mem_support_map.1 mem; simp only [length_words]; omega)
    ⟨k, fun p => (polynomial p.n).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (le_scale List.mem_cons_self) 2) k)⟩
  have short : PolyBounded fun n => n + length (X n) + 1 + 2 :=
    ((PolyBounded.id.add (SoftO.polyBounded input)).add (.const 1)).add (.const 2)
  have overhead := ((PolylogBounded.log short.quasiPolyBounded 2).add (.const 1)).pow c
  refine ⟨_, (total.add (.const 1 nonneg)).mul_polylog overhead, M,
    eventually_atTop.2 ⟨n₀, fun n large x => (runs ⟨n, large, x⟩ _ (Nat.le_floor (Nat.cast_le.2 ?_))).1⟩⟩
  rw [Nat.log2_eq_log_two]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right (Nat.add_le_add_right (scale_input_le n x) 2))) c)

theorem of_samples (hX : Sized X a) (hY : Sized Y b) (le : b ≤ a) (growth : Grows a T)
    (h : WordRAM.Samples (fun p : Call X n₀ => T p.n) fun p => (A p.n p.x).map words) : HasExponent .programs a A :=
  hasExponent_of_samples hX.param.nonneg (.of_param hX.param) ((Grows.of_param hY.param).mono le) growth h

end TriangleKeys.Models.Programs
