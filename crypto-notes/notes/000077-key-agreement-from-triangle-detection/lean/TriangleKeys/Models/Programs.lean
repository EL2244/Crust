import TriangleKeys.Models.Programs.Machines

/-!
# Programs obey the seven rules

Each rule calls the given machines as subroutines, and moves lists of bits between them.
-/

namespace TriangleKeys.Models.Programs
open Complexity WordRAM Filter Shared

variable {X Y Z : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] [∀ n, Written (Z n)] {a b c : ℝ} {N : ℕ → ℕ}
  {A : ∀ n, X n → Law (Y n)}

theorem of_formula {f : ∀ n, X n → Y n} {F : ℕ → (ℕ → F2) → ℕ → ℕ} (hX : Sized X a) (hY : Sized Y c) (le : c ≤ a)
    (formula : Formula (a - c) F) (spec : ∀ n x k, F n (bit x) k = (bit (f n x) k).val) :
    HasExponent .programs a fun n x => .pure (f n x) := by
  obtain ⟨T, small, entry⟩ := fast_formula X formula (sub_nonneg.2 le)
  have all : Grows a fun n => length (Y n) * (T n + 1) :=
    ((Grows.of_param hY.param).mul (small.add (.const 1 (sub_nonneg.2 le)))).mono (by linarith)
  have copied : Fast (fun p : Call X 0 => length (Y p.n) * (T p.n + 1) + length (X p.n))
      fun p => ((⟨p.n, p.x⟩ : Indexed X), 0) := (Call.fast_indexed .self fun _ => Nat.le_add_left ..).pair (.const 0)
  have result := (fast_row hY.param (fun p : Indexed X => F p.n (bit p.x)) entry).comp copied fun _ => Nat.le_add_right ..
  exact of_samples hX hY le (all.add (.of_param hX.param))
    (result.congr (g := fun p : Call X 0 => words (f p.n p.x)) fun p => by simp [words_eq_ofFn, spec])

theorem coins (hN : Param N a) : HasExponent .programs a fun n (_ : Unit) => unif (Str (N n)) := by
  have draw : WordRAM.Samples (fun N : ℕ => N)
      fun N => (unif (Fin N → ZMod 2)).map fun r => List.ofFn fun i => (r i).val := by fast
  refine hasExponent_of_samples (n₀ := 0) hN.nonneg (.const 0 hN.nonneg) ((Grows.of_param hN).of_le (by simp)) (.of_param hN)
    ((draw.comp (fast_param hN (Call.fast_size .self)) fun _ => le_rfl).congr fun p => congrArg _ (funext fun r => ?_))
  rw [words, write_str, List.map_ofFn]
  rfl

theorem bind {B : ∀ n, Y n → Law (Z n)} (hX : Sized X a) (hY : Sized Y a) (hZ : Sized Z a) (hA : HasExponent .programs a A)
    (hB : HasExponent .programs a B) : HasExponent .programs a fun n x => (A n x).bind (B n) := by
  obtain ⟨S, small, first⟩ := exists_runs hX hA
  obtain ⟨T, small', second⟩ := exists_runs hY hB
  obtain ⟨n₀, first, second⟩ := (first.and second).exists
  -- What the first machine prints stands for an element of `Y n`.
  let meaning (p : Call X n₀) : List ℕ → Y p.n := @Function.invFun _ _ (A p.n p.x).nonempty words
  have written (p : Call X n₀) (y : Y p.n) : words (meaning p (words y)) = words y :=
    have := (A p.n p.x).nonempty
    Function.invFun_eq (f := words) ⟨y, rfl⟩
  have input : Fast (fun q : {q : Σ _ : Call X n₀, List ℕ // q.2 ∈ ((A q.1.n q.1.x).map words).support} =>
      S q.1.1.n + T q.1.1.n) fun q => (⟨q.1.1.n, q.1.1.large, meaning q.1.1 q.1.2⟩ : Call Y n₀) := by
    refine Call.fast_mk (Call.fast_size Fast.self.subtypeVal.sigmaFst) (.congr (f := (·.1.2)) (by fast) fun q => ?_)
    obtain ⟨y, -, printed⟩ := Law.mem_support_map.1 q.2
    rw [← printed, written]
  have both := (first.samples.mono fun p => Nat.le_add_right _ (T p.n)).bind_support
    (ν := fun p l => (B p.n (meaning p l)).map words) (second.samples.comp input fun _ => Nat.le_add_left .. :)
  exact of_samples hX hZ le_rfl (small.add small') (both.congr fun p =>
    (A p.n p.x).bind_congr fun y => second.respects p.n p.large _ _ (written p y).symm)

theorem keep (hX : Sized X a) (hY : Sized Y a) (h : HasExponent .programs a A) :
    HasExponent .programs a fun n x => (A n x).map fun y => (x, y) := by
  obtain ⟨T, small, runs⟩ := exists_runs hX h
  obtain ⟨n₀, runs⟩ := runs.exists
  have input := Grows.of_param hX.param
  have both := (runs.samples.mono fun p => Nat.le_add_right _ (length (X p.n))).map (φ := fun p l => words p.x ++ l)
    ((Call.fast_words Fast.self.sigmaFst).append .var fun _ => (length_words _).trans_le (Nat.le_add_left ..))
  exact hasExponent_of_samples hX.param.nonneg input (input.add (.of_param hY.param)) (small.add input)
    (both.congr fun p => by simp [Law.map_map, words, write_pair])

/-- One entry is cut out of an array. -/
theorem fast_entry (hX : Sized X b) :
    Fast (fun q : Σ p : Indexed fun n => Fin (N n) → X n, Fin (N p.n) => length (X q.1.n)) fun q => words (q.1.x q.2) := by
  have row := fast_row (T := fun _ => 0) hX.param (fun (p : Indexed fun n => Fin (N n) → X n) k => (bit p.x k).val)
    (Indexed.fast_bit Fast.self.fst Fast.self.snd)
  refine (row.comp (φ := fun q : Σ p : Indexed fun n => Fin (N n) → X n, Fin (N p.n) => (q.1, q.2.val)) (by fast)
    (by simp)).congr fun q => (words_eq_ofFn _).trans (congrArg _ (funext fun k => ?_))
  rw [← bit_table q.1.x q.2 k.2, rank_fin]

theorem batch (hX : Sized X b) (hY : Sized Y b) (hN : Param N c) (h : HasExponent .programs b A) :
    HasExponent .programs (c + b) fun n (x : Fin (N n) → X n) => Law.pi fun i => A n (x i) := by
  obtain ⟨S, small, runs⟩ := exists_runs hX h
  obtain ⟨n₀, runs⟩ := runs.exists
  let T (n : ℕ) := S n + length (X n) + length (Y n) + 1
  let Inputs := {p : Indexed fun n => Fin (N n) → X n // n₀ ≤ p.n}
  have total : Grows (c + b) fun n => N n * T n :=
    (Grows.of_param hN).mul (((small.add (.of_param hX.param)).add (.of_param hY.param)).add (.const 1 hX.param.nonneg))
  have calls (n : ℕ) : N n ≤ N n * T n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have reads (n : ℕ) : length (Fin (N n) → X n) ≤ N n * T n := length_array.trans_le (Nat.mul_le_mul_left _ (by grind))
  have writes (n : ℕ) : length (Fin (N n) → Y n) ≤ N n * T n := length_array.trans_le (Nat.mul_le_mul_left _ (by grind))
  -- The input is copied into an array, from which the argument of each call is cut out.
  have input : Fast (fun q : Σ p : Inputs, Fin (N p.1.n) => T q.1.1.n) fun q => Call.mk q.1.1.n q.1.2 (q.1.1.x q.2) :=
    Call.fast_mk (Indexed.fast_size Fast.self.sigmaFst.subtypeVal)
      ((fast_entry (N := N) hX).call (fun q : Σ p : Inputs, Fin (N p.1.n) => ⟨q.1.1, q.2⟩) Fast.self.same (by grind))
  have all : WordRAM.Samples (fun p : Inputs => N p.1.n * T p.1.n) fun p => Law.pi fun i => (A p.1.n (p.1.x i)).map words :=
    .pi (fast_param hN (Indexed.fast_size Fast.self.subtypeVal))
      ((runs.samples.comp input (by grind)).mono fun q => le_share q.2 le_rfl) fun _ => calls _
  have outputs : WordRAM.Samples (fun p : Call (fun n => Fin (N n) → X n) n₀ => N p.n * T p.n)
      fun p => (Law.pi fun i => A p.n (p.x i)).map fun y i => words (y i) :=
    (all.call (fun p : Call _ n₀ => ⟨⟨p.n, p.x⟩, p.large⟩) (.subtypeMk (Call.fast_indexed .self fun _ => reads _))
      fun _ => le_rfl).congr fun _ => (Law.pi_map _ fun _ => words).symm
  -- The printed lists are joined.
  refine hasExponent_of_samples (add_nonneg hN.nonneg hX.param.nonneg) (total.of_le reads) (total.of_le writes) total
    ((outputs.bind_support (ν := fun _ lists => .pure (List.ofFn lists).flatten) (.pure ?_)).congr
      fun p => Law.bind_congr _ fun y => congrArg Law.pure (words_array y))
  refine ((fast_param hN (Call.fast_size Fast.self.subtypeVal.sigmaFst)).ofFn (by fast)
    fun _ => calls _).flatten (fun _ => List.length_ofFn.trans_le (calls _)) fun q => ?_
  obtain ⟨y, -, printed⟩ := Law.mem_support_map.1 q.2
  rw [← printed, ← words_array, length_words]
  exact writes _

theorem iterate {f : ∀ n, X n → X n} (hX : Sized X a) (hN : Param N 0)
    (h : HasExponent .programs a fun n x => .pure (f n x)) : HasExponent .programs a fun n x => .pure ((f n)^[N n] x) := by
  obtain ⟨T, small, runs⟩ := exists_runs hX h
  obtain ⟨n₀, runs⟩ := runs.exists
  let state (p : Call X n₀) (i : ℕ) : Call X n₀ := ⟨p.n, p.large, (f p.n)^[i] p.x⟩
  have round : Fast (fun p : Call X n₀ => T p.n) fun p => state p 1 := Call.fast_mk (Call.fast_size .self) runs.samples
  have all : Fast (fun p : Call X n₀ => N p.n * (T p.n + 1)) fun p => state p (N p.n) := by
    refine Fast.forRange state (fun _ _ p => state p 1) (fun p _ => T p.n) (fast_param hN (Call.fast_size .self)) .self
      ((Call.fast_size .self).small_one ?_)
      (round.comp (by fast) fun q => (congrArg (T ·.n) q.2.2).le)
      (fun p i _ => congrArg (Call.mk p.n p.large) (Function.iterate_succ_apply' ..)) (Within.self.mono (by simp))
    rintro p B two - size _ ⟨i, -, rfl⟩
    exact List.forall_mem_cons.2 ⟨size, fun _ mem => (words_lt_two _ _ mem).le.trans two⟩
  exact of_samples hX hX le_rfl (((Grows.of_param hN).mul (small.add (.const 1 hX.param.nonneg))).mono (zero_add a).le)
    (Call.fast_words all :)

theorem resize (hX : Sized X b) (hY : Sized Y b) (hN : Param N a) (grows : Tendsto N atTop atTop)
    (h : HasExponent .programs b A) : HasExponent .programs (a * b) fun n => A (N n) := by
  obtain ⟨T, small, runs⟩ := exists_runs hX h
  obtain ⟨n₀, runs⟩ := runs.exists
  obtain ⟨n₁, large⟩ := eventually_atTop.1 (grows.eventually (eventually_ge_atTop n₀))
  have resized {S : ℕ → ℕ} (h : Grows b S) : Grows (a * b) fun n => S (N n) := h.comp hN grows hX.param.nonneg
  have input : Fast (fun p : Call (fun n => X (N n)) n₁ => T (N p.n)) fun p => (⟨N p.n, large _ p.large, p.x⟩ : Call X n₀) :=
    Call.fast_mk (fast_param hN (Call.fast_size .self)) (Call.fast_words (X := fun n => X (N n)) .self)
  exact hasExponent_of_samples (mul_nonneg hN.nonneg hX.param.nonneg) (resized (.of_param hX.param))
    (resized (.of_param hY.param)) (resized small) (runs.samples.comp input fun _ => le_rfl :)

end TriangleKeys.Models.Programs
