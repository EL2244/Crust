import ConstantNoise.RunCost.Run

/-!
# The cost of a run

A run of an experiment costs the attacker's own T, a comparison for each decapsulation query, 2^36 for each challenge
and 2^36 for each key. The attacker's hash queries pay for themselves and for the encryptions that the simulation makes.

The folder `RunCost` has the routines, in the notation of `Programs`.

* `HashTable` and `Hashing`: the hash blocks are sampled when they are first used.
* `Compress` and `Encryption`: Enc with its compression, Sim, and honest keys.
* `Archive` and `Books`: the stored ciphertexts, the counters of the chains, and the savings that pay for encrypting.
* `Answers`, `Setup` and `Run`: each kind of query, the work before the attacker starts, and the whole simulation.

Here the three experiments are put together from them.
-/

noncomputable section
namespace ConstantNoise
open Complexity
variable {U c T qD time : ℕ} {A : Attacker U}

/-! ## Planting the input -/

theorem computes_update {ι β : Type} [Bits ι] [Faithful ι] [Fintype ι] [DecidableEq ι] [Bits β] :
    Computes (fun p : (ι → β) × ι × β => Function.update p.1 p.2.1 p.2.2) (Fintype.card ι * (2 * len ι + len β + 2)) := by
  refine Computes.pi fun i => ?_
  show Updates (fun (s : Unit) (p : (ι → β) × ι × β) => (s, Function.update p.1 p.2.1 p.2.2 i)) _
  refine .of_program ((Tests.eq (.const i) IsProj.id.snd.fst).branch
    (program% (_, _, new) => return new) (program% (old, _) => return old i)) (by omega) fun s p => ?_
  rw [Function.update_apply]
  exact apply_ite _ _ _ _

theorem computes_plantKey (few : U ≤ 2 ^ 7) :
    Computes (fun p : (Fin U → KeyMatrix) × Fin U × KeyMatrix => Function.update p.1 p.2.1 p.2.2) (6 * 10 ^ 9 * U) := by
  have := len_fin_le few
  refine computes_update.mono ?_
  rw [Fintype.card_fin, len_keyMatrix, Nat.mul_comm U]
  exact Nat.mul_le_mul_right U (by omega)

theorem len_challengeIndex (hU : U ≤ 2 ^ 7) (hc : c ≤ 2 ^ 64) : len (Fin U × Fin c) ≤ 71 :=
  len_prod.trans_le (Nat.add_le_add (len_fin_le hU) (len_fin_le hc))

theorem computes_plantBody (hU : U ≤ 2 ^ 7) (hc : c ≤ 2 ^ 64) :
    Computes (fun p : (Fin U × Fin c → Body) × (Fin U × Fin c) × Body => Function.update p.1 p.2.1 p.2.2) (10 ^ 8 * (U * c)) := by
  have := len_challengeIndex hU hc
  refine computes_update.mono ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, len_body, Nat.mul_comm (U * c)]
  exact Nat.mul_le_mul_right (U * c) (by omega)

theorem samples_honestKeys : Samples (fun _ : Unit => honestKey.iid (Fin U)) (21 * 10 ^ 9 * U) :=
  (Samples.pi fun _ : Fin U => samples_honestKey).mono (by count_bits; omega)

theorem samples_honestBodies : Samples (honestBodies (U := U) c) (45 * 10 ^ 9 * (U * c)) :=
  .of_program (Samples.pi fun t : Fin U × Fin c => samples_noisyParities.comp_proj (IsProj.id.at t.1))
    (by count_bits; omega)

/-! ## Looking at the outcome -/

/-- Go through all challenges, and look for Ask at the chosen ones. -/
theorem tests_asks {ι : Type} [Bits ι] [Faithful ι] (short : len ι ≤ 71) (index : Fin U × Fin c → ι) :
    Tests (fun (b : Books) (p : (ι × (Fin U × Fin c → Message)) × Labels U c) =>
      ∃ t, index t = p.1.1 ∧ Outcome.Asks ⟨p.2.1, p.2.2, b⟩ t (p.1.2 t)) (30000 * (U * c) + 200) := by
  have asks := (Tests.any Books.tests_complete).comp computes_messageInput
  have one (t : Fin U × Fin c) := (Tests.eq (.const (index t)) IsProj.id.fst.fst).and
    (asks.comp_proj (.of fun p : (ι × (Fin U × Fin c → Message)) × Labels U c => (p.2.1 t.1, p.2.2 t, p.1.2 t)))
  refine (Tests.any fun t => (one t).mono (u := 29000) (by rw [Fintype.card_fin]; omega)).mono ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

open Classical in
theorem cheapWatch_key (few : U ≤ 2 ^ 7) :
    CheapWatch fun (p : Fin U × (Fin U × Fin c → Message)) o => .pure (decide (∃ t, o.Asks (p.1, t) (p.2 (p.1, t)))) :=
  (tests_asks ((len_fin_le few).trans (by omega)) Prod.fst).toBool.performs.congr fun _ _ => by
    simp only [Law.map_pure, Prod.exists, exists_and_left, exists_eq_left]

open Classical in
theorem cheapWatch_message (hU : U ≤ 2 ^ 7) (hc : c ≤ 2 ^ 64) :
    CheapWatch fun (p : (Fin U × Fin c) × (Fin U × Fin c → Message)) o => watchMessage o p.1 (p.2 p.1) :=
  (tests_asks (len_challengeIndex hU hc) fun t => t).toBool.performs.congr fun _ _ => by
    simp only [watchMessage, Law.map_pure, exists_eq_left]

theorem tests_belowTally : Tests (fun (b : Books) (p : Str 119 × Salt) => num p.1 < b.tally p.2) 1200 := by
  have widen := (isProj_shift (IsProj.id (α := Str 119)) 128 0 0).computes
  refine .of_program (program% (l, salt) =>
    let tally ← Updates.lookup.zoom (IsPart.snd.trans .fst) at salt
    let l' ← widen.updates at l
    let less ← (Binary.hasCirc_lt 128).computes.updates at (l', tally)
    return less) (by count_bits; omega) fun b p => ?_
  simp [num_bin (show num p.1 < 2 ^ 128 by have := num_lt p.1; omega), Books.tally]

open Classical in
theorem cheapWatch_salt (hU : U ≤ 2 ^ 7) (hc : c ≤ 2 ^ 64) :
    CheapWatch fun (p : (Fin U × Fin c) × (Fin U × Fin c → Message)) o => watchSalt o p.1 (p.2 p.1) := by
  have short := len_challengeIndex hU hc
  have one (t : Fin U × Fin c) := (Tests.eq (.const t) IsProj.id.fst).and
    (tests_belowTally.comp_proj (.of fun p : (Fin U × Fin c) × Str 119 × (Fin U × Fin c → Salt) => (p.2.1, p.2.2 t)))
  refine Performs.of_program (program% ((t, _), _, salts) =>
    let l ← (Samples.string 119).performs at ()
    let below ← (Tests.any fun t => (one t).mono (u := 2000) (by omega)).toBool at (t, l, salts)
    return below) ?_ fun _ _ => ?_
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  · simp only [watchSalt, exists_eq_left, Law.map_map, Law.map_bind, Law.pure_bind, Law.map_pure, Law.bind_pure_comp]

/-! ## The three experiments -/

section
variable [NeZero U] (within : A.Within T qD (U * c)) (hU : U ≤ 2 ^ 7) (hN : U * c ≤ 2 ^ 64)
  (budget : T + 125000000 * qD + 63 * 10 ^ 9 * (U * c) + 60 * 10 ^ 9 * U ≤ time) (short : time < 2 ^ 143)
include within hU hN budget short

theorem keyExperiment_is_cheap : Experiment time (keyExperiment A c) := by
  have positive := Nat.pos_of_neZero U
  have hc : c ≤ 2 ^ 64 := (Nat.le_mul_of_pos_left c positive).trans hN
  refine Procedure.of_program (program% input =>
    let ν ← Samples.fin U (by omega) at ()
    let honest ← samples_honestKeys at ()
    let M ← computes_plantKey hU at (honest, ν, input)
    let Z ← samples_honestBodies (c := c) at M
    let m ← Samples.uniform (Fin U × Fin c → Message) at ()
    let asks ← procedure_simulate within hU hc (cheapWatch_key hU) at ((M, Z, m), ν, m)
    return asks) ?_
  unfold_costs
  count_bits
  omega

theorem columnExperiment_is_cheap [NeZero c] {watch : Outcome U c → Fin U × Fin c → Message → Law Bool}
    (cheap : CheapWatch fun (p : (Fin U × Fin c) × (Fin U × Fin c → Message)) o => watch o p.1 (p.2 p.1)) :
    Experiment time (columnExperiment A c watch) := by
  have positive := Nat.pos_of_neZero U
  have hc : c ≤ 2 ^ 64 := (Nat.le_mul_of_pos_left c positive).trans hN
  refine Procedure.of_program (program% (key, body) =>
    let ν ← Samples.fin U (by omega) at ()
    let t ← Samples.largeFin c (by omega) at ()
    let honest ← samples_honestKeys at ()
    let M ← computes_plantKey hU at (honest, ν, key)
    let bodies ← samples_honestBodies (c := c) at M
    let m ← Samples.uniform (Fin U × Fin c → Message) at ()
    let Z ← computes_plantBody hU hc at (bodies, (ν, t), body)
    let outcome ← procedure_simulate within hU hc cheap at ((M, Z, m), (ν, t), m)
    return outcome) ?_ fun _ => ?_
  · unfold_costs
    count_bits
    omega
  · rw [columnExperiment, unif_prod]
    rfl

end

/-- **The cost of a run.** -/
theorem experiments_are_cheap : ExperimentsAreCheap := by
  intro U c _ _ T qD A hU hN within time total short
  have positive := Nat.pos_of_neZero U
  have hc : c ≤ 2 ^ 64 := (Nat.le_mul_of_pos_left c positive).trans hN
  have budget : T + 125000000 * qD + 63 * 10 ^ 9 * (U * c) + 60 * 10 ^ 9 * U ≤ time := by omega
  exact ⟨keyExperiment_is_cheap within hU hN budget short,
    columnExperiment_is_cheap within hU hN budget short (cheapWatch_message hU hc),
    columnExperiment_is_cheap within hU hN budget short (cheapWatch_salt hU hc)⟩

end ConstantNoise
