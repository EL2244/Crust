import RandomWiring.Algorithms.Hashing
import RandomWiring.Depth
import Shared.Cryptography.Indist

/-!
# Noticing the fault with a solver

The attacker switches the fault on and off pseudorandomly, hashes the ciphertexts, and gives the results to the solver.
The hashes for the right guesses are a known function of the tested words, since these words determine the intended
cipher. If the switch were uniform, then the other hashes would be noise, and the solver would find the words. The whole
experiment is a small circuit, so a pseudorandom switch does as well (Lemma 14.3).
-/

-- The inputs of the circuits are deeply nested tables.
set_option synthInstance.maxSize 2048

noncomputable section
namespace RandomWiring.WithSolver
open Complexity Cryptography

variable {F X Q Aux : Type} [Words F] [Bits X] [Fintype Q] [Bits Aux] {μ l n Z : ℕ}

/-- The known function: encrypt the sample of plaintexts with the intended cipher, and hash. -/
def labels (θ : Fin n → Idx X → F2) (E : Aux × (Q → F) × X → X) (z : (Aux × Sample F X Q l n) × (Q → F)) (q : Q) :
    Pad F l :=
  pads θ (fun q b i k t => E (z.1.1, z.2, z.1.2 q b i k t)) q (z.2 q)

theorem size_labels (θ : Fin n → Idx X → F2) {E : Aux × (Q → F) × X → X} {T : ℕ} (small : HasCirc E T) (pos : 0 < l) :
    HasCirc (labels (l := l) θ E) (len (Q → F → Pad F l) * (3 + n * (len X + T + 1))) := by
  have hashed := size_pads (l := l) θ
    (y := fun (z : (Aux × Sample F X Q l n) × (Q → F)) q b i k t => E (z.1.1, z.2, z.1.2 q b i k t))
    fun q b i k t => small.comp_proj (by fun_prop)
  exact ((hasCirc_rightEntries (by simpa using Nat.le_mul_of_pos_right (width F) pos)).comp
    (hashed.prodMk (IsProj.id.snd.hasCirc (s := 0)))).mono (le_of_eq (by ring))

variable (F X Q Aux) in
/-- The hint problem is long enough for blocks of `n` bits, and the switch has enough points for the solver. -/
structure Room (n μ l Z : ℕ) : Prop where
  block : len X = n
  words : Fintype.card Q ≤ n ^ 2
  aux : len Aux ≤ l
  large : 16 ≤ n
  guesses : Fintype.card F * width F ≤ n
  long : n ^ 5 ≤ l
  l_le : l ≤ Z
  points : Z ^ 6 ≤ 2 ^ μ
  μ_le : μ ≤ n

namespace Room
variable (room : Room F X Q Aux n μ l Z)
include room

theorem pow_le {k : ℕ} (le : k ≤ 5) : n ^ k ≤ l :=
  (Nat.pow_le_pow_right (by linarith [room.large]) le).trans room.long

theorem n_le : n ≤ l := by simpa using room.pow_le (k := 1) (by omega)

theorem len_hints : len (Q → F → Pad F l) ≤ n ^ 3 * l :=
  calc _ = Fintype.card Q * (Fintype.card F * width F) * l := by simp [mul_assoc]
    _ ≤ n ^ 2 * n * l := Nat.mul_le_mul_right _ (Nat.mul_le_mul room.words room.guesses)

theorem hidden_bits : Fintype.card Q * width F ≤ l :=
  (Nat.mul_le_mul room.words ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans room.guesses)).trans
    (room.pow_le (k := 3) (by omega))

/-- The known function and its parameter fit into the hint problem. -/
theorem fits : len (Q → F → Pad F l) * (3 + n * (len X + l + 1)) + len (Aux × Sample F X Q l n) +
    5 * len (Q → F → Pad F l) ≤ l ^ 3 := by
  have large := room.large
  have n_le := room.n_le
  have each : 8 + n * (2 * n + l + 1) ≤ 8 * (n * l) := by nlinarith
  have aux : len Aux ≤ 8 * n ^ 4 * l * l :=
    room.aux.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by positivity) (by omega)))
  calc _ = len (Q → F → Pad F l) * (8 + n * (2 * n + l + 1)) + len Aux := by
        simp only [len_prod, len_fun, len_F2, Fintype.card_fin, room.block]
        ring
    _ ≤ n ^ 3 * l * (8 * (n * l)) + 8 * n ^ 4 * l * l := Nat.add_le_add (Nat.mul_le_mul room.len_hints each) aux
    _ = n ^ 4 * 16 * l ^ 2 := by ring
    _ ≤ l * l ^ 2 := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ large).trans room.long)
    _ = l ^ 3 := by ring

theorem enough_points : Fintype.card (Slot F (Fin (Z ^ 3)) Q l) * n ≤ 2 ^ μ :=
  calc _ = Z ^ 3 * len (Q → F → Pad F l) * n := by simp
    _ ≤ Z ^ 3 * (Z * Z) * Z := Nat.mul_le_mul (Nat.mul_le_mul_left _ (room.len_hints.trans
        (Nat.mul_le_mul ((room.pow_le (by omega)).trans room.l_le) room.l_le))) (room.n_le.trans room.l_le)
    _ = Z ^ 6 := by ring
    _ ≤ 2 ^ μ := room.points

end Room

variable [AddCommGroup X] [LinearBits X]

/-- A probabilistic circuit finds the tested words, except with probability `δ`, if the switch is drawn from `Ψ`. -/
def Finds (finder : Law (Aux × (Q → F → Str μ → X) × (Q → F → Str μ → X) → Q → F)) (E : Aux × (Q → F) × X → X)
    (Ψ : Law (Str μ → F2)) (δ : ℝ) : Prop :=
  ∀ σ V x Γ, (∀ q b p, Γ q b p = 0 ↔ b = V q) →
    (finder.ex fun A => Ψ.pr fun ψ => A (σ, x, seen (fun q b p => E (σ, V, x q b p)) Γ ψ) ≠ V) ≤ δ

/-- Steps 1 to 3 of the paper's proof: the attack works if the switch is a uniform function. -/
theorem finds_of_uniform (room : Room F X Q Aux n μ l Z) (solved : HintSolved l Z) {E : Aux × (Q → F) × X → X}
    (small : HasCirc E l) : ∃ finder, IsRandomCircuit finder (Z ^ 16) ∧ Finds (μ := μ) finder E (unif _) (2 / n) := by
  have n_pos : 0 < n := by linarith [room.large]
  have n_le : n ≤ Z := room.n_le.trans room.l_le
  have large : 16 ≤ Z := room.large.trans n_le
  obtain ⟨point⟩ : Nonempty (Slot F (Fin (Z ^ 3)) Q l × Fin n ↪ Str μ) :=
    Function.Embedding.nonempty_of_card_le (by simpa using room.enough_points)
  choose solver size finds using fun θ : Fin n → Idx X → F2 =>
    solved.find_words (size_labels θ small (n_pos.trans_le room.n_le)) room.hidden_bits room.fits room.l_le (by omega)
  refine ⟨(unif _).bind fun θ => (solver θ).map fun A z =>
    A fun j => ((z.1, sample point z.2.1 j), pads θ (sample point z.2.2 j)), ?_, fun σ V x Γ vanishes => ?_⟩
  · simp only [IsRandomCircuit, Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨θ, -, A, mem, rfl⟩
    refine ((size θ A mem).comp (HasCirc.pi_const fun j => HasCirc.prodMk (s := 0)
      (IsProj.hasCirc (by unfold sample; fun_prop))
      (size_pads (T := 0) θ fun q b i k t => IsProj.hasCirc (by unfold sample; fun_prop)))).mono ?_
    have hints : len (Q → F → Pad F l) ≤ Z ^ 4 :=
      room.len_hints.trans (Nat.mul_le_mul (Nat.pow_le_pow_left n_le 3) room.l_le)
    rw [Fintype.card_fin, room.block]
    monomial_bound large
  -- The parity is bad if it misses the fault in some slot of a wrong guess.
  let bad (θ : Fin n → Idx X → F2) : Prop := ∃ s : Slot F (Fin (Z ^ 3)) Q l, s.2.2.1 ≠ V s.2.1 ∧ flips point Γ θ s = 0
  have rare : (unif _).pr bad ≤ 1 / n := by
    refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ n) fun s => ?_).trans ?_
    · by_cases guess : s.2.2.1 = V s.2.1
      · exact (Law.pr_eq_zero _ fun θ wrong => wrong.1 guess).trans_le (by positivity)
      · exact (Law.pr_mono _ fun _ => And.right).trans
          (pr_flips_eq_zero point Γ fun p => (vanishes _ _ p).not.2 guess).le
    · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast room.enough_points.trans (Nat.pow_le_pow_right Nat.two_pos room.μ_le)
  have solver_error : 1 / (Z : ℝ) ≤ 1 / n := one_div_le_one_div_of_le (by positivity) (Nat.cast_le.2 n_le)
  rw [Law.ex_bind, show (2 / n : ℝ) = 1 / n + 1 / n by ring]
  refine (Law.ex_le_add_pr _ (by positivity) (fun θ => Law.ex_le_const _ fun A => Law.pr_le_one ..)
    fun θ good => ?_).trans (add_le_add solver_error rare)
  obtain ⟨noise, uniform, hints⟩ := exists_noise point Γ point.injective (fun q b p => E (σ, V, x q b p))
    (fun q p => (vanishes q _ p).2 rfl) (fun s wrong zero => good ⟨s, wrong, zero⟩) n_pos
  refine le_of_eq_of_le ?_ (finds θ (fun j => (σ, sample point x j)) V)
  simp only [Law.ex_map, hints]
  rw [Law.pr_prod, ← uniform]
  rfl

/-- Step 4: whether the attack succeeds is a small test on the truth table of the switch. -/
theorem Finds.of_pseudorandom (room : Room F X Q Aux n μ l Z) (long : 17 ≤ μ) {E : Aux × (Q → F) × X → X} {finder}
    {Ψ : Law (Str μ → F2)} {δ ε : ℝ} (finds : Finds finder E (unif _) δ) (size : IsRandomCircuit finder (Z ^ 16))
    (pseudorandom : Ψ ≈[2 ^ μ ^ 2, ε] unif _) : Finds finder E Ψ (δ + ε) := by
  classical
  intro σ V x Γ vanishes
  refine le_trans ?_ (add_le_add (finds σ V x Γ vanishes) (finder.ex_const ε).le)
  rw [← Law.ex_add]
  refine Law.ex_mono_support _ fun A mem => ?_
  generalize (fun q b p => E (σ, V, x q b p)) = clean
  have answers : HasCirc (seen clean Γ) _ :=
    HasCirc.pi_const fun q => HasCirc.pi_const fun b => HasCirc.pi_const fun p =>
      (HasCirc.table fun c : F2 => clean q b p + if c = 1 then Γ q b p else 0).comp_proj (IsProj.apply p)
  have output := ((size A mem).comp_proj (f := fun y => (σ, x, y)) (by fun_prop)).comp answers
  have test : HasCirc (fun ψ => if A (σ, x, seen clean Γ ψ) = V then (1 : F2) else 0) (2 ^ μ ^ 2) := by
    refine ((hasCirc_eq_const V).comp output).mono (le_trans (b := (2 ^ μ) ^ 17) ?_ ?_)
    · have Z_le : Z ≤ 2 ^ μ := (Nat.le_self_pow (by omega) Z).trans room.points
      have n_le : n ≤ 2 ^ μ := room.n_le.trans (room.l_le.trans Z_le)
      have words : Fintype.card Q ≤ 2 ^ μ := room.words.trans ((room.pow_le (by omega)).trans (room.l_le.trans Z_le))
      have guesses : Fintype.card F ≤ 2 ^ μ := (Nat.le_mul_of_pos_right _ width_pos).trans (room.guesses.trans n_le)
      have narrow : width F ≤ 2 ^ μ := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans (room.guesses.trans n_le)
      have large := room.large.trans n_le
      rw [show Fintype.card (Str μ) = 2 ^ μ by simp]
      simp only [len_fun, len_word, len_F2, ZMod.card, room.block]
      generalize 2 ^ μ = B at Z_le n_le words guesses narrow large
      monomial_bound large
    · rw [sq, pow_mul]
      exact Nat.pow_le_pow_right (by positivity) long
  exact pr_not_le_of_indist pseudorandom test

/-- The coins of the procedure are the switch and, for each circuit `E`, a circuit that finds the words. -/
theorem nonempty_procedure [Finite X] [Finite Aux] {e : ℕ} (d : ℕ) {δ : ℝ} (room : Room F X Q Aux n μ l Z)
    (long : 17 ≤ μ) (formulas : PseudorandomFormulas μ e (2 ^ μ ^ 2)) (solved : HintSolved l Z) (error : 3 / n ≤ δ) :
    Nonempty (RecoveryProcedure F X Q Aux μ e d l δ) := by
  classical
  obtain ⟨Ψ, shallow, pseudorandom⟩ := formulas
  have Z_le : Z ^ 16 ≤ 2 ^ μ ^ 2 := by
    rw [sq, pow_mul 2]
    exact (Nat.pow_le_pow_left ((Nat.le_self_pow (by omega) Z).trans room.points) 16).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  have n_le : n ≤ 2 ^ μ ^ 2 := room.n_le.trans (room.l_le.trans ((Nat.le_self_pow (by omega) Z).trans Z_le))
  replace pseudorandom : Ψ ≈[2 ^ μ ^ 2, 1 / n] unif _ := pseudorandom.mono le_rfl
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (by linarith [room.large])) (Nat.cast_le.2 n_le))
  have each (E : Aux × (Q → F) × X → X) :
      ∃ finder, HasCirc E l → IsRandomCircuit finder (Z ^ 16) ∧ Finds finder E Ψ (2 / n + 1 / n) := by
    by_cases small : HasCirc E l
    · obtain ⟨finder, size, finds⟩ := finds_of_uniform room solved small
      exact ⟨finder, fun _ => ⟨size, finds.of_pseudorandom room long size pseudorandom⟩⟩
    · exact ⟨.pure 0, fun absurd => (small absurd).elim⟩
  choose finder works using each
  refine ⟨{
    Coins := _
    coins := (Law.pi finder).prod Ψ
    switch := fun ω => if HasDepth e ω.2 then ω.2 else fun _ => 0
    depth_switch := fun ω => by split_ifs with depth; exacts [depth, HasDepth.const 0]
    recover := fun ω E => if HasCirc (ω.1 E) (Z ^ 16) then ω.1 E else fun _ => 0
    size_recover := fun ω E _ => by split_ifs with size; exacts [size.mono Z_le, (IsProj.const 0).hasCirc]
    recovers := fun E small σ V faulty x tests => ?_ }⟩
  choose Γ vanishes shows using tests.shows
  obtain ⟨size, finds⟩ := works E small
  refine le_trans (le_of_eq ?_) ((finds σ V x Γ vanishes).trans (le_of_eq_of_le (by ring) error))
  rw [Law.pr_prod, ← Law.ex_pi_apply finder E]
  refine Law.ex_congr_support _ fun A mem => Law.pr_congr_support _ fun ψ drawn => ?_
  rw [Law.mem_support_pi] at mem
  simp only [ite_eq_left (shallow ψ drawn), ite_eq_left (size (A E) (mem E)), shows _ _ _ ψ (shallow ψ drawn)]
  rfl

end RandomWiring.WithSolver
