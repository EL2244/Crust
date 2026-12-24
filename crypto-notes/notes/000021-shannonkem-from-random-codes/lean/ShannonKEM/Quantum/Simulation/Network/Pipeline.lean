import ShannonKEM.Quantum.Simulation.Network.InPlace
/-!
# Pipelines and prefix sums

Two ways to save depth. In a pipeline, the bits of a long register follow each other through the stages
of a network. Prefix sums take two binary trees.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.Turns
open Classical Sum Function Finset
variable {Ω R C C' Y : Type} {g d : ℝ}

/-- **A pipeline.** Each of `B` columns passes through `S` stages. When column `i` meets stage `s`, a cell
changes both. This happens at time `s + i`, so the depths add up where they would otherwise multiply. -/
theorem pipeline {S B : ℕ} (wiring : ℕ → C' ≃ C) (stage : Ω → Fin S → ℕ → Bits R)
    (column : Ω → ℕ → Fin B → Bits C)
    (cell : Turns g d
      (fun p : Ω × Fin S × Fin B => stage p.1 p.2.1 p.2.2 ⧺ column p.1 p.2.1 p.2.2 ∘ wiring p.2.1)
      fun p => stage p.1 p.2.1 (p.2.2 + 1) ⧺ column p.1 (p.2.1 + 1) p.2.2 ∘ wiring p.2.1) :
    Turns (S * B * g) ((S + B) * d) (fun ω => uncurry (stage ω · 0) ⧺ uncurry (column ω 0))
      fun ω => uncurry (stage ω · B) ⧺ uncurry (column ω S) := by
  let state (t : ℕ) (ω : Ω) : Bits (Fin S × R ⊕ Fin B × C) :=
    (fun p => stage ω p.1 (min (t - p.1) B) p.2) ⧺ fun p => column ω (min (t - p.1) S) p.1 p.2
  have step (t : ℕ) :
      Turns (Fintype.card {p : Fin S × Fin B // p.1.1 + p.2.1 = t} * g) d (state t) (state (t + 1)) := by
    refine (cell.parallel fun ω (p : {p : Fin S × Fin B // p.1.1 + p.2.1 = t}) => (ω, p.1)).inside
      (fun p => p.2.map (Prod.mk p.1.1.1) fun c => (p.1.1.2, wiring p.1.1.1 c)) ?_ ?_ ?_
    · rintro ⟨⟨⟨s, i⟩, (now : s.1 + i.1 = t)⟩, r⟩ ⟨⟨⟨s', i'⟩, (now' : s'.1 + i'.1 = t)⟩, r'⟩ h
      obtain ⟨rfl, rfl⟩ : s = s' ∧ i = i' := by cases r <;> cases r' <;> simp at h <;> omega
      cases r <;> cases r' <;> simpa using h
    · rintro ω ⟨⟨⟨s, i⟩, (now : s.1 + i.1 = t)⟩, r | c⟩
      · exact ⟨congrArg (stage ω s · r) (by dsimp only; omega),
          congrArg (stage ω s · r) (by dsimp only; omega)⟩
      · exact ⟨congrArg (column ω · i (wiring s c)) (by dsimp only; omega),
          congrArg (column ω · i (wiring s c)) (by dsimp only; omega)⟩
    · rintro ω (⟨s, r⟩ | ⟨i, c⟩) idle
      · refine congrArg (stage ω s · r) (by_contra fun busy => ?_)
        dsimp only at busy
        exact idle (⟨(s, ⟨t - s, by omega⟩), by dsimp only; omega⟩, inl r) rfl
      · refine congrArg (column ω · i c) (by_contra fun busy => ?_)
        dsimp only at busy
        exact idle (⟨(⟨t - i, by omega⟩, i), by dsimp only; omega⟩, inr ((wiring (t - i)).symm c))
          (by simp)
  have upTo (t : ℕ) : Turns ((univ.filter fun p : Fin S × Fin B => p.1.1 + p.2.1 < t).card * g) (t * d)
      (state 0) (state t) := by
    induction t with
    | zero => exact (wires id fun _ _ => rfl).mono (by simp) (by simp)
    | succ t ih =>
      refine (ih.trans (step t)).mono (le_of_eq ?_) (by push_cast; linarith)
      rw [← add_mul, ← Nat.cast_add, Fintype.card_subtype, card_filter, card_filter, card_filter,
        ← sum_add_distrib]
      exact congrArg (fun n : ℕ => n * g) (sum_congr rfl fun p _ => by split_ifs <;> omega)
  refine ((upTo (S + B)).congr ?_ ?_).mono ?_ (by simp)
  · rintro ω (⟨s, r⟩ | ⟨i, c⟩) <;> simp [state]
  · rintro ω (⟨s, r⟩ | ⟨i, c⟩)
    exacts [congrArg (stage ω s · r) (by dsimp only; omega),
      congrArg (column ω · i c) (by dsimp only; omega)]
  · rw [filter_true_of_mem fun p _ => by omega]
    simp

/-- **Prefix sums.** Add up the pairs, take the prefix sums of these, and fill in the other positions. -/
theorem prefixSums (n : ℕ) : Turns (4 * (2 ^ n - 1)) (4 * n) (fun (v : ℕ → Bit) (i : Fin (2 ^ n)) => v i)
    fun v (i : Fin (2 ^ n)) => ∑ j ∈ range (i + 1), v j := by
  induction n with
  | zero =>
    exact (wires id fun v i => by simp [show i.1 = 0 by omega]).mono (by simp) (by simp)
  | succ n ih =>
    let odd (v : ℕ → Bit) (i : Fin (2 ^ n)) := v (2 * i + 1)
    let sums (v : ℕ → Bit) (i : Fin (2 ^ n)) := ∑ j ∈ range (2 * (i + 1)), v j
    have pairs (v : ℕ → Bit) (m : ℕ) : ∑ j ∈ range m, (v (2 * j + 1) + v (2 * j)) =
        ∑ j ∈ range (2 * m), v j := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]; ac_rfl
    have middle : Turns _ _ (fun v => odd v ⧺ fun i => odd v i + v (2 * i)) fun v => sums v ⧺ odd v :=
      ((ih.comap fun (v : ℕ → Bit) j => v (2 * j + 1) + v (2 * j)).beside odd).rewire id Sum.swap
        (fun _ _ => rfl) fun v => by rintro (i | i); exacts [pairs v _, rfl]
    refine mono ((((add odd fun v i => v (2 * i)).trans middle).trans (add sums odd)).rewire
      ((fun i => ⟨2 * i + 1, by omega⟩) ⧺ fun i => ⟨2 * i, by omega⟩)
      (fun i => if i.1 % 2 = 1 then inl ⟨i / 2, by omega⟩ else inr ⟨i / 2, by omega⟩)
      (by rintro v (i | i) <;> rfl) (fun v i => ?_) ?_ fun i j => ?_)
      (by rw [Fintype.card_fin, pow_succ]; push_cast; linarith) (by push_cast; linarith)
    · split_ifs
      · exact congrArg (fun m => ∑ j ∈ range m, v j) (by dsimp only; omega)
      · show ∑ j ∈ range (2 * (i.1 / 2) + 1 + 1), v j + v (2 * (i.1 / 2) + 1) = _
        rw [sum_range_succ, (by decide : ∀ a b : Bit, a + b + b = a), show 2 * (i.1 / 2) = i by omega]
    · rintro (i | i) (j | j) <;> simp [Fin.ext_iff] <;> omega
    · dsimp only
      split_ifs <;> simp [Fin.ext_iff] <;> omega

/-- Prefix sums of whole registers. -/
theorem prefixSums_of [Fintype Y] {m n : ℕ} (few : m ≤ 2 ^ n) (v : Ω → Fin m → Bits Y) :
    Turns (Fintype.card Y * (4 * (2 ^ n - 1))) (4 * n) (fun ω => uncurry (v ω))
      fun ω => uncurry fun i o => ∑ j, if j ≤ i then v ω j o else 0 := by
  have padded : Turns 0 0 (fun ω => uncurry (v ω)) fun ω (p : Y × Fin (2 ^ n)) => bitAt (v ω · p.1) p.2 :=
    pad (fun p => (p.2, p.1.castLE few)) (fun ω p => by simp [bitAt, uncurry])
      fun ω p unused => dite_eq_right fun h => unused (⟨p.2, h⟩, p.1) rfl
  refine ((padded.trans ((prefixSums n).parallel fun ω o => bitAt (v ω · o))).rewire id
    (fun p => (p.2, p.1.castLE few)) (fun _ _ => rfl) ?_ injective_id ?_).mono (by simp) (by simp)
  · rintro ω ⟨i, o⟩
    show ∑ j ∈ range (i + 1), bitAt (v ω · o) j = ∑ j, _
    rw [show range (i + 1) = (range m).filter (· ≤ i.1) by ext; simp; omega, sum_filter,
      ← Fin.sum_univ_eq_sum_range fun j => if j ≤ i.1 then bitAt (v ω · o) j else 0]
    simp [bitAt]
  · simp +contextual [Injective, Fin.ext_iff]

end ShannonKEM.KEM.Simulation.Turns
