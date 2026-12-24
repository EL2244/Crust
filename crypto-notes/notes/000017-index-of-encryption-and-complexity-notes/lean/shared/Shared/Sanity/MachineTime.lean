import Shared.Complexity.Classes.Membership
import Shared.Complexity.Computability.PartrecTypes
import Shared.Complexity.Definitions.Bits
import Shared.Complexity.Machines.StackEquivalence
import Shared.Complexity.Machines.Time
import Shared.Sanity.MachineModel

/-!
# Time and space bounds

This file tests `PolyTime`, `PolyDecidable`, `PolyTimeIn`, `TimesPoly`, `LogSpace`, Karp reductions and the calculus `PTime`.
It extends the comparison with Mathlib's stack machines, shows for each notion a function inside and one outside, and
shows what a statement gains or loses from the types of its arguments and results.
-/

noncomputable section

namespace Complexity.Sanity.MachineTime

open TuringMachine MachineModel

/-! ## The bounds -/

section
variable {α : Type} [Coded α] {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a} {T : α → ℕ}

/-- Polynomial time agrees with that of Mathlib's stack machines, also for results whose type depends on the argument. -/
theorem polyTime_iff_tm2_dependent :
    PolyTime f ↔ Nonempty (Turing.TM2ComputableInPolyTime encode id fun a => encode (f a)) := by
  constructor
  · intro h
    have strings : PTime (fun a : α => enc (encode a)) fun a => encode (f a) :=
      (h.ptime.pull id (PTime.of_encode (f := fun a : α => a) PTree.self)).encode
    obtain ⟨A, time, bd, runs⟩ := PTree.tm2PolyOn (inp := fun a : α => encode a) strings
    obtain ⟨p, le⟩ := polyBd_iff_polynomial.1 bd
    exact ⟨⟨A, p, fun a => outputsInTime_mono (runs a).some (le _)⟩⟩
  · rintro ⟨A⟩
    have strings := TM2PolyOn.ptree (x := fun a : α => encode a) (y := fun a => encode (f a))
      ⟨A.toTM2ComputableAux, _, polyBd_eval A.time, fun a => ⟨A.outputsFun a⟩⟩
    exact (PTime.of_encode (f := f) (strings.pull id (PTime.self (α := α)).encode)).polyTime

/-- For maps on strings, polynomial time is Mathlib's on the plain strings, with no code on Mathlib's side. -/
theorem polyTime_iff_tm2_strings {g : List Bool → List Bool} :
    PolyTime g ↔ Nonempty (Turing.TM2ComputableInPolyTime id id g) := by
  constructor
  · intro h
    obtain ⟨A, time, bd, runs⟩ := PTree.tm2PolyOn (inp := fun x : List Bool => x) h.ptime
    obtain ⟨p, le⟩ := polyBd_iff_polynomial.1 bd
    exact ⟨⟨A, p, fun a => outputsInTime_mono (runs a).some (le _)⟩⟩
  · rintro ⟨A⟩
    exact PTime.polyTime (TM2PolyOn.ptree (x := fun x : List Bool => x) (y := g)
      ⟨A.toTM2ComputableAux, _, polyBd_eval A.time, fun a => ⟨A.outputsFun a⟩⟩)

/-- A machine has to write its whole result. -/
theorem codeLength_le_of_computesIn {M : TuringMachine} (h : M.ComputesIn f T) (a : α) : codeLength (f a) ≤ T a :=
  (h a).length_le

/-- An exponential outgrows every polynomial. -/
theorem not_two_pow_le (k c : ℕ) : ¬∀ n, 2 ^ n ≤ (k * n + k) ^ c := fun h => by
  have small := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) c one_lt_two).const_mul_left ((2 * k) ^ c)
  obtain ⟨n, le, pos⟩ := ((small.def (c := 1 / 2) (by norm_num)).and (Filter.eventually_ge_atTop 1)).exists
  have nat : 2 ^ n ≤ (2 * k) ^ c * n ^ c := by
    rw [← mul_pow]
    exact (h n).trans (Nat.pow_le_pow_left (by nlinarith) c)
  have real : (2 : ℝ) ^ n ≤ (2 * k) ^ c * n ^ c := by exact_mod_cast nat
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at le
  have : (0 : ℝ) < 2 ^ n := by positivity
  linarith

/-- Multiplication and division of numbers in binary take polynomial time. -/
theorem polyTime_mul_div :
    PolyTime fun p : Binary ℕ × Binary ℕ => (Binary.mk (p.1.val * p.2.val), Binary.mk (p.1.val / p.2.val)) := by
  polytime

/-- Writing `2 ^ n` in binary takes polynomial time, and writing it in unary does not. -/
theorem polyTime_two_pow : (PolyTime fun n : ℕ => Binary.mk (2 ^ n)) ∧ ¬PolyTime fun n : ℕ => 2 ^ n := by
  refine ⟨by polytime, fun ⟨_, c, h⟩ => not_two_pow_le 2 c fun n => ?_⟩
  have := codeLength_le_of_computesIn h n
  simp only [codeLength_nat] at this
  exact le_trans (by omega) this

/-- One passes from unary to binary in polynomial time, and not back. -/
theorem polyTime_unary_binary : (PolyTime fun n : ℕ => Binary.mk n) ∧ ¬PolyTime fun n : Binary ℕ => n.val := by
  refine ⟨by polytime, fun h => polyTime_two_pow.2 ?_⟩
  exact (h.call polyTime_two_pow.1.ptime).polyTime

/-- Some decidable set of strings is not decidable in polynomial time. -/
theorem exists_decidable_not_polyDecidable : ∃ A : Set (List Bool), IsDecidable A ∧ ¬PolyDecidable A := by
  obtain ⟨L, mem, hard⟩ := exists_mem_E_notMem_P
  obtain ⟨M, _, h⟩ := (polyTimeIn_pow_iff (b := fun _ => 2) (k := List.length) (.const 2) PTime.self.length).2
    (mem_E_iff.1 mem)
  exact ⟨L, ⟨M, _, h⟩, fun easy => hard (mem_P_iff.2 easy)⟩

/-- With a bound of zero, `PolyTimeIn` and `TimesPoly` are polynomial time. -/
theorem polyTimeIn_zero : (PolyTimeIn (fun _ => 0) f ↔ PolyTime f) ∧ (TimesPoly (fun _ => 0) f ↔ PolyTime f) := by
  simp [PolyTimeIn, TimesPoly, PolyTime]

/-- Time `T` times a polynomial is polynomial in `T`. -/
theorem polyTimeIn_of_timesPoly (h : TimesPoly T f) : PolyTimeIn T f :=
  let ⟨M, c, h⟩ := h
  ⟨M, c + 1, fun a => (h a).mono <| by
    dsimp only
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) c)⟩

/-- The number `4 ^ n` can be written in unary in time polynomial in `2 ^ n`, and not in time `2 ^ n · poly(n)`. -/
theorem polyTimeIn_not_timesPoly :
    (PolyTimeIn (fun n : ℕ => 2 ^ n) fun n => 4 ^ n) ∧ ¬TimesPoly (fun n : ℕ => 2 ^ n) fun n => 4 ^ n := by
  have four (n : ℕ) : 4 ^ n = 2 ^ n * 2 ^ n := mul_pow 2 2 n
  refine ⟨(polyTimeIn_pow_iff (b := fun _ => 2) (k := fun n => n) (.const 2) .self).2 ?_,
    fun ⟨_, c, h⟩ => not_two_pow_le 2 c fun n => ?_⟩
  · exact ((PTime.paddedBy_bound _).mulNat (PTime.paddedBy_bound _)).congr four
  · have := codeLength_le_of_computesIn h n
    simp only [codeLength_nat, four] at this
    have pos : 0 < 2 ^ n := Nat.two_pow_pos n
    have : (2 ^ n + 1) * 2 ^ n ≤ (2 ^ n + 1) * (2 * n + 2) ^ c := le_trans (by nlinarith) this
    exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos _)

/-- With a polynomial bound `T` there is still no time to write `2 ^ n` in unary. -/
theorem not_polyTimeIn_two_pow (k : ℕ) : ¬PolyTimeIn (· ^ k) fun n : ℕ => 2 ^ n := fun h =>
  polyTime_two_pow.2 (h.polyTime (PTime.self.pbound.pow k))

/-- The bound `T` is not given to the machine: whatever `T` is, the function is computable. -/
theorem turingComputable_of_polyTimeIn (h : PolyTimeIn T f) : TuringComputable f :=
  let ⟨M, _, h⟩ := h
  ⟨M, _, h⟩

/-- Whatever `T` is, a function on numbers that takes time polynomial in `T` is computable in Mathlib's sense. -/
theorem computable_of_polyTimeIn {g : ℕ → ℕ} {T : ℕ → ℕ} (h : PolyTimeIn T g) : Computable g :=
  let ⟨M, _, h⟩ := h
  TuringComputable.computable ⟨M, _, h⟩

/-- The identity takes logarithmic space, since input and output are not counted. -/
theorem logSpace_id : LogSpace fun a : α => a :=
  ⟨copier, _, 0, fun a => copier_outputs (encode a), fun _ _ k => k.elim0⟩

/-- Logarithmic space is contained in polynomial time, although the definition puts no bound on the time. -/
theorem polyTime_of_logSpace (h : LogSpace f) : PolyTime f := by
  obtain ⟨M, T, c, out, space⟩ := h
  obtain ⟨d, hd⟩ := M.exists_time_of_space
  have len : PBound (enc : α → Tree) codeLength := PTime.self.codeLength.pbound
  refine PTime.polyTime (.of_encode (ptime_of_outputs PTime.self.encode ?_ fun a => hd _ _ _ _ (out a) (space a)))
  refine ((len.add (.const 2)).mul ((len.two_pow_of_le_log (d * c) fun _ => le_rfl).mul
    (.const (2 ^ (d * (c + 1)))))).of_le fun a => le_of_eq ?_
  rw [← pow_add]
  congr 2
  ring

/-- The number `2 ^ n` cannot be written in unary in logarithmic space. -/
theorem not_logSpace_two_pow : ¬LogSpace fun n : ℕ => 2 ^ n := fun h => polyTime_two_pow.2 (polyTime_of_logSpace h)

/-- A reduction keeps both answers: only the full set reduces to a full set. -/
theorem karpReduces_univ {A : Set α} : (A ≤ₚ (Set.univ : Set Unit)) ↔ A = Set.univ :=
  ⟨fun ⟨_, _, h⟩ => Set.eq_univ_of_forall fun a => (h a).2 trivial,
    fun h => ⟨fun _ => (), (PTime.const ()).polyTime, by simp [h]⟩⟩

/-- Some set of strings has no reduction to the set `{true}` of bits. -/
theorem exists_not_reduces : ∃ A : Set (List Bool), ¬A ≤ₚ ({true} : Set Bool) :=
  let ⟨A, _, hard⟩ := exists_decidable_not_polyDecidable
  ⟨A, fun h => hard (h.polyDecidable (by polytime))⟩

end

/-! ## What the type of an argument or of a result gives away

Each of these holds by the conventions alone. -/

/-- Every function on a finite type takes polynomial time. A bound for each `n` separately says nothing. -/
theorem polyTime_of_finite {X Y : Type} [Coded X] [Coded Y] [Finite X] (g : X → Y) : PolyTime g :=
  (PTime.app (fun _ : X => g) (fun x => x) (.const g) .self).polyTime

/-- The composite numbers, written in unary, are recognized in polynomial time. -/
theorem polyDecidable_composite : PolyDecidable {n : ℕ | ∃ d < n, 1 < d ∧ d ∣ n} := by polytime

/-- Satisfiability of a function that is given as a table is decided in polynomial time. -/
theorem polyDecidable_table : PolyDecidable {f : Σ n, (Fin n → Bool) → Bool | ∃ x, f.2 x = true} := by
  have table : PTime enc fun f : Σ n, (Fin n → Bool) → Bool =>
      (allOf (Fin f.1 → Bool)).map fun x => (x, f.2 x) :=
    (PTree.self.snd).congr fun f => by simp only [enc, Tree.snd, List.map_map]; rfl
  have found : PDec enc fun f : Σ n, (Fin n → Bool) → Bool =>
      ∃ p ∈ (allOf (Fin f.1 → Bool)).map fun x => (x, f.2 x), p.2 = true := by ptime
  exact (found.congr fun f => by simp).polyDecidable

open Classical in
/-- A subtype is a promise, and a promise can carry advice: every set is easy on the inputs that come with the answer. -/
theorem polyDecidable_of_promise (H : Set ℕ) :
    PolyDecidable {p : {p : ℕ × Bool // p.2 = decide (p.1 ∈ H)} | p.1.1 ∈ H} := by
  have answer : PolyTime fun p : {p : ℕ × Bool // p.2 = decide (p.1 ∈ H)} => p.1.2 := by polytime
  exact (answer.ptime.congr fun p => p.2.symm).polyTime

open Classical in
/-- An injective code can hide work: every set is easy for some way of writing numbers. -/
theorem exists_coded_polyDecidable (H : Set ℕ) : ∃ code : Coded ℕ, @PolyDecidable ℕ code H :=
  let code : Coded ℕ := .comap (fun n => (n, decide (n ∈ H))) fun _ _ h => (Prod.mk.inj h).1
  ⟨code, @PTime.polyTime ℕ code _ _ _ PTree.self.snd⟩

/-- The length of an argument is free: whatever `g` is, a machine reads `g n` from a string of that length. -/
theorem polyTime_length_of_argument (g : ℕ → ℕ) : PolyTime fun p : Σ n, Fin (g n) → Bool => g p.1 := by
  have table : PTime enc fun p : Σ n, Fin (g n) → Bool =>
      (allOf (Fin (g p.1))).map fun i => (⟨i, p.2 i⟩ : Σ _, Bool) := PTree.self.snd
  exact (table.length.congr fun p => by simp).polyTime

/-- The length of a result is not free: a machine that writes a string of `m a` bits computes `m`. -/
theorem polyTime_length_of_result {α : Type} [Coded α] {m : α → ℕ} {g : ∀ a, Fin (m a) → F2} (h : PolyTime g) :
    PolyTime m :=
  ((PTime.allOf h.ptime.listed).length.congr fun a => by simp).polyTime

/-! ## The calculus of trees -/

/-- A family of maps is computed in the calculus exactly if one machine computes it from the parameter and the argument. -/
theorem ptime_ext_iff {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
    {f : ∀ a, X a → Y a} :
    PTime (ext enc X) (fun p => f p.1 p.2) ↔ PolyTime fun p : Σ a, X a => f p.1 p.2 := polyTime_iff_ptime.symm

/-- The result depends on nothing but the code of the parameters. -/
theorem enc_eq_of_ptime {α : Type} {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a} (h : PTime e f)
    {a b : α} (same : e a = e b) : enc (f a) = enc (f b) :=
  let ⟨_, _, _, ev⟩ := h
  (ev a).unique (same ▸ ev b)

/-- The numbers below `n` can be listed in polynomial time, and the strings of `n` bits cannot. -/
theorem listed_fin_not_strings : (Listed enc fun n : ℕ => Fin n) ∧ ¬Listed enc fun n : ℕ => Fin n → Bool :=
  ⟨.fin .self, fun h => polyTime_two_pow.2 ((PTime.allOf h).length.congr fun n => by simp).polyTime⟩

/-- The strings of `n` bits have short codes, and the numbers up to `2 ^ n` do not, being written in unary. -/
theorem bounded_strings_not_numbers :
    (Bounded enc fun n : ℕ => Fin n → Bool) ∧ ¬Bounded enc fun n : ℕ => Fin (2 ^ n + 1) := by
  refine ⟨by ptime, fun ⟨b, ⟨c, hc⟩, le⟩ => not_two_pow_le 2 c fun n => ?_⟩
  have short : (enc (2 ^ n)).size ≤ b n := le n (Fin.last _)
  have := hc n
  simp only [size_enc_nat] at short this
  exact le_trans (by omega) this

end Complexity.Sanity.MachineTime
