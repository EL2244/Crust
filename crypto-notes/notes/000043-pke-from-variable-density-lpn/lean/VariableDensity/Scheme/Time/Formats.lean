import Shared.Complexity.Math.ListSum
import Shared.Complexity.WordRAM.Fast.Lists
import VariableDensity.Scheme.Time.Machine

/-!
# Reading and printing

The algorithms work on arrays, and a machine reads and prints lists of bits. Converting between the two takes time about
the length of the list.
-/

noncomputable section
namespace VariableDensity.RAM
open Complexity Complexity.WordRAM

/-- A value in `X N` is written as `n N` bits, and can be printed and read in about that time. It is read from a table `d`
of words, at an offset `o`. -/
structure HasFormat (X : ℕ → Type) [∀ N, Stored (X N)] [∀ N, Written (X N)] (n : ℕ → ℕ) : Prop where
  length : ∀ N (x : X N), (write x).length = n N
  bits : ∀ N (x : X N), ∀ b ∈ write x, b ≤ 1
  fast_length : Fast (fun _ => 0) n
  print : Fast (fun p : Σ N, X N => n p.1) fun p => write p.2
  read : ∃ read : ∀ N, (ℕ → Option ℕ) → ℕ → X N,
    (Fast (fun p : ℕ × (ℕ → Option ℕ) × ℕ => n p.1) fun p => read p.1 p.2.1 p.2.2) ∧
    ∀ N (x : X N) d o, (∀ i < n N, d (o + i) = (write x)[i]?) → read N d o = x

variable {X Y : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Written (X N)] [∀ N, Stored (Y N)] [∀ N, Written (Y N)] {m n : ℕ → ℕ}

namespace HasFormat

theorem nothing : HasFormat (fun _ => Fin 0 → F2) fun _ => 0 where
  length _ _ := rfl
  bits _ _ := nofun
  fast_length := .const 0
  print := Fast.nil
  read := ⟨fun _ _ _ => 0, .emptyArray, fun _ _ _ _ _ => Subsingleton.elim ..⟩

theorem bit : HasFormat (fun _ => F2) fun _ => 1 where
  length _ _ := rfl
  bits _ b := List.forall_mem_singleton.2 (Nat.le_of_lt_succ (ZMod.val_lt b))
  fast_length := .const 1
  print := by simp only [write]; fast
  read := ⟨fun _ d o => ((d o).getD 0 : ℕ), by fast, fun _ b d o h => by simp [show d o = some b.val from h 0 one_pos]⟩

theorem pair (hX : HasFormat X m) (hY : HasFormat Y n) : HasFormat (fun N => X N × Y N) fun N => m N + n N where
  length N p := by simp [write, hX.length, hY.length]
  bits N p := List.forall_mem_append.2 ⟨hX.bits N p.1, hY.bits N p.2⟩
  fast_length := hX.fast_length.addNat hY.fast_length
  print := .append (hX.print.call (fun p : Σ N, X N × Y N => ⟨p.1, p.2.1⟩) (by fast) fun _ => Nat.le_add_right ..)
    (hY.print.call (fun p : Σ N, X N × Y N => ⟨p.1, p.2.2⟩) (by fast) fun _ => Nat.le_add_left ..) (by simp [hX.length])
  read := by
    obtain ⟨first, fast₁, correct₁⟩ := hX.read
    obtain ⟨second, fast₂, correct₂⟩ := hY.read
    have skip := hX.fast_length.call (T' := fun _ => 0) (fun p : ℕ × (ℕ → Option ℕ) × ℕ => p.1) (by fast) fun _ => le_rfl
    refine ⟨fun N d o => (first N d o, second N d (o + m N)), .pair (fast₁.mono fun _ => Nat.le_add_right ..)
      (fast₂.call (fun p : ℕ × (ℕ → Option ℕ) × ℕ => (p.1, p.2.1, p.2.2 + m p.1)) (by fast) fun _ => Nat.le_add_left ..),
      fun N p d o h => Prod.ext (correct₁ _ _ _ _ fun i lt => ?_) (correct₂ _ _ _ _ fun i lt => ?_)⟩
    · simp [h i (by omega), write, List.getElem?_append_left, hX.length, lt]
    · simp [add_assoc, h (m N + i) (by omega), write, List.getElem?_append_right, hX.length]

theorem array (h : HasFormat X n) (pos : ∀ N, 0 < N → 0 < n N := by intros; positivity) :
    HasFormat (fun N => Fin N → X N) fun N => N * n N :=
  have length (N) (f : Fin N → X N) : (write f).length = N * n N := by simp [write, h.length]
  have flat (N) (f : Fin N → X N) : write f = (List.ofFn fun i => write (f i)).flatten := by rw [List.ofFn_eq_map]; rfl
  have le (N : ℕ) : N ≤ N * n N := N.eq_zero_or_pos.elim (by omega) fun h => Nat.le_mul_of_pos_right N (pos N h)
  { length
    bits N f := List.forall_mem_flatMap.2 fun i _ => h.bits N (f i)
    fast_length := Fast.self.mulNat h.fast_length
    print := by
      simp only [flat] at length ⊢
      refine .flatten (.ofFn (by fast) (.lam (by fast) ?_ fun _ => le _) fun _ => le _) (by simp [le])
        fun _ => (length ..).le
      exact h.print.call (fun p : Σ p : (Σ N, Fin N → X N), Fin p.1 => ⟨p.1.1, p.1.2 p.2⟩) (by fast)
        fun p => le_share p.2 le_rfl
    read := by
      obtain ⟨entry, quick, correct⟩ := h.read
      have skip := h.fast_length.call (T' := fun _ => 0) (fun p : ℕ × (ℕ → Option ℕ) × ℕ => p.1) (by fast) fun _ => le_rfl
      refine ⟨fun N d o i => entry N d (o + i * n N), .lam (by fast) ?_ fun _ => le _,
        fun N f d o table => funext fun i => correct _ _ _ _ fun j lt => ?_⟩
      · exact quick.call (fun p : Σ p : ℕ × (ℕ → Option ℕ) × ℕ, Fin p.1 => (p.1.1, p.1.2.1, p.1.2.2 + p.2 * n p.1.1))
          (by fast) fun p => le_share p.2 le_rfl
      · rw [add_assoc, table _ (by linarith [Nat.mul_le_mul_right (n N) (Nat.add_one_le_of_lt i.isLt)])]
        rw [flat, ← take_drop_flatten_ofFn (fun i => h.length N (f i)) i, List.getElem?_take_of_lt lt, List.getElem?_drop] }

theorem string : HasFormat Cryptography.Str fun N => N := by simpa only [mul_one] using bit.array

theorem matrix : HasFormat (fun N => Matrix (Fin N) (Fin N) F2) fun N => N * N := string.array

end HasFormat

/-! ## Machines -/

/-- An input of a machine. -/
structure Input (X : ℕ → Type) where
  N : ℕ
  value : X N

/-- The machine receives the number `N`, followed by the value written out. -/
def Input.words (a : Input X) : List ℕ := a.N :: write a.value

instance : Stored (Input X) := .comap Input.words

variable {T : ℕ → ℕ}

theorem HasFormat.fast_parse (h : HasFormat X m) (reads : ∀ N, m N ≤ T N) :
    Fast (fun a : Input X => T a.N) fun a => (⟨a.N, a.value⟩ : Σ N, X N) := by
  obtain ⟨read, quick, correct⟩ := h.read
  have list : Fast (fun a : Input X => T a.N) Input.words := Fast.self.same
  have size : Fast (fun a : Input X => T a.N) fun a => a.N := list.headD (.const 0)
  have table := (list.tail.index fun a => (h.length ..).trans_le (reads a.N)).snd
  exact size.sigmaMk ((quick.comp (size.pair (table.pair (.const 0))) fun a => reads a.N).congr fun a =>
    (correct _ _ _ _ fun i _ => by rw [Nat.zero_add]; rfl).symm)

/-- **From an algorithm on arrays to a machine.** Let one attempt take time `T N`, which is polynomial and covers the lengths
of input and output. Then the expected time is `T N` times a power of `log (N + T N)`. -/
theorem HasFormat.exists_machine {k : ℕ} {μ : ∀ N, X N → Law (Y N)} (input : HasFormat X m) (output : HasFormat Y n)
    (h : SamplesByRejection (fun p : Σ N, X N => T p.1) fun p => μ p.1 p.2)
    (reads : ∀ N, m N < T N) (prints : ∀ N, n N ≤ T N) (poly : ∀ N, T N ≤ (N + 2) ^ (k + 1)) :
    ∃ (M : Machine) (c : ℕ), ∀ N x, Draws M (N :: write x) ((μ N x).map write) (budget (T N) (N + T N + 2) c) := by
  have parse := input.fast_parse fun N => (reads N).le
  have print : Fast (fun p : Σ a : Input X, Y a.N => T p.1.N) fun p => write p.2 :=
    output.print.call (fun p : Σ a : Input X, Y a.N => ⟨p.1.N, p.2⟩) (parse.sigmaFst.weaken.sigmaMk .var) fun _ => prints _
  have short (a : Input X) : a.words.length ≤ T a.N := (input.length ..).trans_lt (reads a.N)
  obtain ⟨M, c, draws⟩ := SamplesByRejection.exists_machine (input := Input.words (X := X)) (k := k)
    (μ := fun a => (μ a.N a.value).map write) ((h.call _ parse fun _ => le_rfl).map print) short
    (by simpa [output.length] using fun (a : Input X) _ _ => prints a.N)
    fun a => (poly a.N).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (le_scale List.mem_cons_self) 2) _)
  refine ⟨M, c, fun N x => (draws ⟨N, x⟩).mono ?_⟩
  have small : scale (Input.mk N x).words ≤ N + T N := scale_le_iff.2 ⟨(short _).trans (Nat.le_add_left ..),
    List.forall_mem_cons.2 ⟨Nat.le_add_right .., fun b mem => (input.bits N x b mem).trans (by have := reads N; omega)⟩⟩
  simp only [budget, Nat.log2_eq_log_two]
  gcongr

end VariableDensity.RAM
