import OneInstance.Sanity.CheapSolvers
import OneInstance.Cost.Quantum

/-!
# Very cheap quantum programs do not solve LWE

A quantum gate reads one wire, so at a positive price a cheap quantum program also reads little of its input. The
distribution of its output then depends on few input bits.
-/

noncomputable section
namespace OneInstance
open Complexity Cryptography Matrix Shared.Quantum

/-- The outcome of a measurement is one more bit that has been read. -/
theorem State.HasRead.withOutcome {X : Type} [Bits X] {s : State X} {I : Finset (Idx X)} (read : s.HasRead I)
    {I' : Finset (Idx (X × Bool))} (old : ∀ i ∈ I, Sum.inl i ∈ I') : s.withOutcome.HasRead I' := by
  refine ⟨?_, fun x x' agree => read.memories x.1 x'.1 fun i mem => agree _ (old i mem)⟩
  rintro _ (rfl | ⟨w, mem, rfl⟩)
  · exact .inl ⟨.inr (), rfl⟩
  · obtain ⟨i, rfl⟩ | depends := read.wires w mem
    · exact .inl ⟨.inl i, rfl⟩
    · exact .inr fun x x' agree => depends x.1 x'.1 fun i mem => agree _ (old i mem)

variable {Y Z : Type} [Bits Y] [Bits Z] [Faithful Z] [Fintype Y] [DecidableEq Z] {G : Set QGate} {price k : ℕ}

/-- The distribution of a part `g` of the output depends on at most two input bits for each unit of cost, and on one more
for each bit of that part. -/
theorem QuantumReaches.dependsOnBits (positive : 0 < price) {g : Y → Z} (part : IsProj g) {X : Type} {s : State X}
    {ψ : X → Ket (Fin k → Bool)} {c : ℕ} {p : X → Y → ℝ} (reaches : QuantumReaches G price k s ψ c p) :
    ∀ [Bits X] (I : Finset (Idx X)), s.Ready → s.HasRead I → DependsOnBits ψ I →
      ∃ J : Finset (Idx X), J.card ≤ I.card + 2 * c + len Z ∧
        DependsOnBits (fun x z => ∑ y ∈ Finset.univ.filter (g · = z), p x y) J := by
  classical
  induction reaches with intro _ I ready read state
  | @stop X s ψ c f done =>
    have := Fintype.ofFinite (Idx Z)
    obtain ⟨J, grows, few, -, depend⟩ := read.use (Finset.univ.toList.map fun j x => bit j (g (f x)))
      (List.forall_mem_map.2 fun j _ => done.rewire ready part j)
    rw [List.length_map, Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card, ← len] at few
    refine ⟨J, by omega, fun x x' agree => funext fun z => ?_⟩
    have same : g (f x) = g (f x') := Faithful.inj (funext fun j => List.forall_mem_map.1 depend j (by simp) x x' agree)
    simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, same, state.mono grows x x' agree]
  | step step _ rest =>
    obtain ⟨J, grows, few, read⟩ := step.hasRead read
    obtain ⟨J', few', depends⟩ := rest J (step.ready ready) read (state.mono grows)
    exact ⟨J', by omega, depends⟩
  | @gate X s ψ c p gate w mem _ rest =>
    obtain ⟨J, grows, few, read, depend⟩ := read.use [w] (by simpa using mem)
    obtain ⟨J', few', depends⟩ := rest J ready read fun x x' agree => by
      simp only [depend w (by simp) x x' agree, state.mono grows x x' agree]
    exact ⟨J', by rw [List.length_singleton] at few; omega, depends⟩
  | @measure X s ψ c p i _ rest =>
    let I' : Finset (Idx X ⊕ Unit) := I.disjSum Finset.univ
    have old (i) (mem : i ∈ I) : Sum.inl i ∈ I' := Finset.inl_mem_disjSum.2 mem
    obtain ⟨J', few, depends⟩ := rest I' ready.withOutcome (read.withOutcome old) fun x x' agree => by
      have outcome : x.2 = x'.2 := Faithful.inj (funext fun _ => agree (.inr ()) (Finset.inr_mem_disjSum.2 (by simp)))
      simp only [outcome, state x.1 x'.1 fun i mem => agree _ (old i mem)]
    have size : I'.card = I.card + 1 := by simp [I']
    have fewer : (Finset.toLeft (α := Idx X) (β := Unit) J').card ≤ J'.card := Finset.card_toLeft_le
    refine ⟨Finset.toLeft (α := Idx X) (β := Unit) J', by change J'.card ≤ I'.card + _ + _ at few; omega,
      fun x x' agree => funext fun z => ?_⟩
    have each (b : Bool) := congrFun (depends (x, b) (x', b) (by
      rintro (i | _) mem
      exacts [agree i (Finset.mem_toLeft.2 mem), rfl])) z
    simp only [Finset.sum_add_distrib, each]

/-- A distribution that depends on few input bits is a random choice among functions of these bits. -/
theorem DependsOnBits.exists_law {X Z : Type} [Bits X] {ν : X → Law Z} {I : Finset (Idx X)} (depends : DependsOnBits ν I)
    (x₀ : X) : ∃ μ : Law (X → Z), (∀ g ∈ μ.support, DependsOnBits g I) ∧ ∀ x, ν x = μ.map (· x) := by
  let seen (x : X) (i : I) : F2 := bit i.1 x
  have through : ν.FactorsThrough seen := fun x x' same => depends x x' fun i mem => congrFun same ⟨i, mem⟩
  refine ⟨(Law.pi (Function.extend seen ν fun _ => ν x₀)).map fun table x => table (seen x), fun g mem => ?_, fun x => ?_⟩
  · obtain ⟨table, -, rfl⟩ := Law.mem_support_map.1 mem
    exact fun x x' agree => congrArg table (funext fun i => agree i.1 i.2)
  · rw [Law.map_map, Law.pi_map_apply, through.extend_apply]

/-- LWE is hard for quantum programs, with no assumption, at any cost at which they must ignore three columns. -/
theorem Parameters.quantum_hard_of_cheap (P : Parameters) (size : P.η = 2 ∨ P.η = 3) (G : Set QGate) {price W : ℕ}
    (positive : 0 < price) (cheap : 2 * W + len Zq + 3 ≤ P.n₀) : P.Hard (quantumPrograms G price) W := by
  classical
  rintro S ⟨μ, programs, same⟩
  let first : Fin P.n₀ := ⟨0, by omega⟩
  have each (A) (drawn : A ∈ μ.support) : P.solves A ≤ 0.43 := by
    obtain ⟨k, reaches⟩ := programs A drawn
    obtain ⟨I, few, depends⟩ := reaches.dependsOnBits positive (IsProj.apply (δ := fun _ : Fin P.n₀ => Zq) first) ∅
      State.start_ready State.start_hasRead fun _ _ _ => rfl
    have guess : DependsOnBits (fun x => (A x).map (· first)) I := fun x x' agree => Law.ext_mass fun z => by
      simpa only [Law.mass_map, Law.pr_eq_sum] using congrFun (depends x x' agree) z
    obtain ⟨ν, functions, marginal⟩ := guess.exists_law 0
    calc P.solves A ≤ P.lwe.planted.ex fun p => ((A p.1).map (· first)).mass (p.2 first) :=
          Law.ex_mono _ fun p => Law.pr_mono _ fun _ right => congrFun right first
      _ = ν.ex fun g => P.lwe.planted.pr fun p => g p.1 = p.2 first := by
          simp only [marginal]
          exact Law.ex_comm _ ν _
      _ ≤ 0.43 := ν.ex_le_const_support fun g mem =>
          P.pr_guess_le size first (by rw [Finset.card_empty] at few; omega) (functions g mem)
  calc P.solves S = μ.ex P.solves := by rw [funext same]; exact Law.ex_comm _ μ _
    _ ≤ 0.43 := μ.ex_le_const_support each
    _ < 1 / 2 := by norm_num

end OneInstance
