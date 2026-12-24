import BlockCiphers.ShortWitnesses.Summation.CombiningSolvers
import BlockCiphers.ShortWitnesses.Summation.RepetitionsOfSolver
import CircuitMinimization.Basic.Reads
import CircuitMinimization.Sums.Solver.LongerLabels
import Foundations.Circuit.Local

/-! # From a slight advantage to all hidden bits

The solver of the hint problem finds one hidden bit with advantage 1/Z. We lengthen the labels, cut them into about Z² slices, run the
solver on each slice and take the majority. The ciphertexts for all slices are too long for the solver, but the circuit that decrypts one
slice reads few of their bits. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str Coord)

variable {n Z : ℕ} (solver : Notions.HintSolved n (n ^ 3) Z) {I : Type} [Fintype I] {D : Str}
include solver

/-- The solver applies to every small circuit, however long its description is. -/
theorem finds_slightly {g : D → (I → F2) → I → V n} (circuit : HasCirc (fun p : D × _ => g p.1 p.2) (n ^ 2))
    (few : Fintype.card I ≤ n) (large : 4 ≤ n) (j : I) : (Coord.two I).Finds g (· j) Z (1 / 2 - 1 / Z) := by
  classical
  obtain ⟨R, short, reads⟩ := circuit_reads_few circuit
  let read (d : D) (i : R) : F2 := bit i.1 (d, (0 : I → F2))
  let fill (e : R → F2) : D := ofBits D id fun i => if h : (.inl i : Idx (D × (I → F2))) ∈ R then e ⟨_, h⟩ else 0
  have free : IsProj fill := (isProj_ofBits id).comp (.pi fun i => by split_ifs; exacts [.apply _, .const _])
  have same (d x) : g (fill (read d)) x = g d x := Faithful.inj (funext fun k => reads k (fill (read d), x) (d, x) (by
    rintro (i | i) hi
    · show bit i (fill (read d)) = bit i d
      rw [bit_ofBits]
      exact dite_eq_left hi
    · rfl))
  obtain ⟨Ω, _, _, A, small, solves⟩ := Coord.Finds.of_hintSolved solver (g := fun e x => g (fill e) x)
    (circuit.comp_proj ((free.comp IsProj.id.fst).prodMk IsProj.id.snd)) few (by
      simp only [len_fun, len_F2, Fintype.card_fin, Fintype.card_coe, mul_one] at short ⊢
      refine (Nat.add_le_add_left short _).trans ?_
      monomial_bound large) j
  refine ⟨Ω, inferInstance, inferInstance, fun ω v => A ω (read v.1, v.2), fun ω => (small ω).comp_proj ?_, fun d x => ?_⟩
  · exact .prodMk (.pi fun i => .bit i.1 (IsProj.id.fst.prodMk (.const _))) IsProj.id.snd
  · simpa only [same] using solves (read d) x

/-- The solver finds all hidden bits of a small instance, if they are two-sided and the labels are at least as long as keys. -/
theorem finds_all (C : Cipher) {E : Str} (long : C.lam ≤ len E) {y : ℕ} {g : D → (I → F2) → I → E}
    (circuit : HasCirc (fun p : D × _ => g p.1 p.2) y) (few : Fintype.card I ≤ y) (t_le : C.t ≤ y) (room : y ^ 4 ≤ n) (n_le : n ≤ Z)
    (secure : Z ^ 10 ≤ C.S) : (Coord.two I).Finds g (fun x => x) (Z ^ 12) (1 / 32 + (Z ^ 10 : ℕ) * C.ε) := by
  have big : 24 ≤ y := (C.long_keys.trans C.lam_le).trans t_le
  have y_le : y ≤ n := (Nat.le_self_pow (by omega) y).trans room
  have bigZ : 24 ≤ Z := by omega
  have yZ : y ≤ Z := by omega
  have IZ : Fintype.card I ≤ Z := by omega
  have tZ : C.t ≤ Z := by omega
  obtain ⟨b, runs, depth, rare⟩ := Kdm.exists_runs (N := y) (Z := Z) (by omega) (by omega)
  replace runs : 2 ^ b ≤ Z ^ 5 := runs.trans (by monomial_bound bigZ)
  replace depth : (b + 2) ^ 2 ≤ Z ^ 4 := depth.trans (by monomial_bound bigZ)
  have slices : 2 ^ b - 1 ≤ Z ^ 5 := (Nat.sub_le ..).trans runs
  obtain ⟨e⟩ : Nonempty (Fin C.lam ↪ Idx E) := Function.Embedding.nonempty_of_card_le (by simpa [card_idx] using long)
  let key (v : E) : C.Key := fun l => bit (e l) v
  have free : IsProj key := .pi fun l => .bit _ .id
  have uniform : law key = unif _ :=
    (law_comp (law_bijective (bitsEquiv E).bijective) fun v l => v (e l)).trans (law_restrict e.injective)
  let P : Str := .of (Fin (2 ^ b - 1) → V n)
  have decrypt (a : I) : LocalCirc (fun p : (D × (I → F2 → (C.on P).Ct)) × (I → F2) =>
      (C.on P).dec (key (g p.1.1 p.2 a), p.1.2 a (p.2 a))) (y ^ 3) := by
    refine ((C.local_dec P).comp (t := y) (.prodMk ?_ ?_)).mono (by monomial_bound big)
    · exact ((free.comp (IsProj.apply (δ := fun _ : I => E) a)).comp_circ
        (circuit.comp_proj (f := fun p : (D × (I → F2 → (C.on P).Ct)) × (I → F2) => (p.1.1, p.2)) (by fun_prop))).localCirc
    · exact (LocalCirc.cases (f := fun c (p : (D × (I → F2 → (C.on P).Ct)) × (I → F2)) => p.1.2 a c) (a := fun p => p.2 a)
        (IsProj.hasCirc (s := 0) (by fun_prop)) fun c => IsProj.localCirc (s := 0) (by fun_prop)).mono (by simp; omega)
  have each (j : I) := finds_of_longer uniform P free (X := .two I) (g := g) (m := Z ^ 9)
    (.majority (b := b) (S := Z) (η := 1 / Z) (by positivity) fun r =>
      finds_slightly solver (D := .of (D × (I → F2 → (C.on P).Ct)))
        ((LocalCirc.pi fun a => (IsProj.apply r).comp_local (decrypt a)).hasCirc.mono (by
          simp only [len_fun, len_F2, Fintype.card_fin, mul_one]
          calc _ ≤ y * n * y ^ 3 := by gcongr
            _ = y ^ 4 * n := by ring
            _ ≤ _ := by rw [sq]; gcongr)) (by omega) (by omega) j)
    (le_trans (by monomial_bound bigZ) secure)
    (by simp only [P, len_fun, len_F2, Fintype.card_fin]; monomial_bound bigZ)
  refine (Coord.Finds.pi each).mono (by monomial_bound bigZ) ?_
  have base : (0 : ℝ) ≤ 1 - (1 / Z) ^ 2 := sub_nonneg.2 (pow_le_one₀ (by positivity)
    ((div_le_one (Nat.cast_pos.2 (by omega))).2 (by exact_mod_cast (by omega : 1 ≤ Z))))
  rw [mul_add, ← mul_assoc]
  exact add_le_add ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) (pow_nonneg base _)).trans rare)
    (mul_le_mul_of_nonneg_right (by rw [← Nat.cast_mul]; exact Nat.cast_le.2 (by monomial_bound bigZ)) C.ε_nonneg)

end CircuitMinimization.Sums
