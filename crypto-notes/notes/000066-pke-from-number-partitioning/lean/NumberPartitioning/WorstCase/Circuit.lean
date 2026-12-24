import NumberPartitioning.WorstCase.PolynomialTime

/-!
# The algorithm as a circuit

Polynomial time gives circuits of polynomial size. The circuit for lattice reduction is handed to the machine as advice, so
the degree of the polynomial does not depend on the quality of the reduction that is asked for.
-/

noncomputable section
namespace NumberPartitioning.WorstCase
open Complexity Cryptography

set_option synthInstance.maxSize 1000

/-- Coins and calls may have any names. -/
theorem exists_reduction {X Y Q A Ω κ : Type} [Bits X] [Bits Y] [Bits Q] [Bits A] [Bits Ω] [AddCommGroup Ω] [LinearBits Ω]
    [Finite Ω] [Fintype κ] (ask : X → Ω → κ → Q) (finish : X → Ω → (κ → A) → Y) {s₁ s₂ s : ℕ}
    (h₁ : HasCirc (fun v : X × Ω => ask v.1 v.2) s₁) (h₂ : HasCirc (fun v : (X × Ω) × (κ → A) => finish v.1.1 v.1.2 v.2) s₂)
    (total : Fintype.card κ + len Ω + s₁ + s₂ ≤ s) : ∃ T : Reduction X Y Q A,
      T.calls ≤ s ∧ T.HasSize s ∧ ∀ S x, T.run S x = (unif Ω).bind (withCalls S (ask x) (finish x)) := by
  let position : Idx Ω ≃ Fin (len Ω) := Finite.equivFin _
  let coins : Str (len Ω) ≃ Ω := (Equiv.arrowCongr position.symm (Equiv.refl F2)).trans (bitsEquiv Ω).symm.toEquiv
  have wiring : IsProj fun ρ => coins ρ :=
    fun j => Or.inl ⟨⟨position j, ()⟩, funext fun ρ => (bit_bitsEquiv_symm j fun i => ρ (position i)).symm⟩
  let call := Fintype.equivFin κ
  refine ⟨⟨len Ω, Fintype.card κ, fun v j => ask v.1 (coins v.2) (call.symm j),
    fun v => finish v.1.1 (coins v.1.2) fun k => v.2 (call k)⟩, by dsimp only; omega, ⟨s₁, s₂, by dsimp only; omega, ?_, ?_⟩,
    fun S x => ?_⟩
  · exact (IsProj.pi fun j => IsProj.apply (δ := fun _ => Q) (call.symm j)).comp_circ
      (h₁.comp_proj (IsProj.id.fst.prodMk (wiring.comp IsProj.id.snd)))
  · exact h₂.comp_proj
      (f := fun v : (X × Str (len Ω)) × (Fin (Fintype.card κ) → A) => ((v.1.1, coins v.1.2), fun k => v.2 (call k)))
      ((IsProj.id.fst.fst.prodMk (wiring.comp IsProj.id.fst.snd)).prodMk (by fun_prop))
  · rw [← law_bijective coins.bijective, law_bind]
    refine Law.bind_congr _ fun ρ => ?_
    have renamed := Law.pi_map_comp (fun j => S (ask x (coins ρ) (call.symm j))) call.injective
    simp only [Equiv.symm_apply_apply] at renamed
    rw [withCalls, ← renamed]
    rfl

/-- All that the circuit depends on. -/
structure Setting : Type where
  m : ℕ
  N₀ : ℕ
  q : ℕ
  [neZero : NeZero q]
  Z : Sizes m N₀
  find : Z.Finder q
  q_le : q ≤ 2 ^ m
  small : HasCirc find Z.n

attribute [local instance] Setting.neZero

/-- A setting has a description of length polynomial in `n`, from which a machine can read the sizes and run lattice
reduction. -/
theorem exists_description : ∃ e : Setting → Tree, Known e (fun a => a.q) (fun a => a.Z) ∧ Callable e (fun a => a.find) ∧
    PBound (fun a : Setting => enc a.Z.n) fun a => (e a).size := by
  let sizes (a : Setting) : Fin 7 → ℕ := ![a.m, a.N₀, a.Z.D, a.Z.r, a.Z.L, a.Z.b, a.Z.n]
  let code (a : Setting) : Tree := .node (enc (Binary.mk a.q)) (enc (sizes a))
  have known {e : Setting → Tree} (h : PTree e code) : Known e (fun a => a.q) fun a => a.Z :=
    have size (i : Fin 7) := PTime.app sizes (fun _ => i) h.snd (.const i)
    ⟨h.fst, size 0, size 1, size 2, size 3, size 4, size 5, size 6⟩
  have short : PBound (fun a : Setting => enc a.Z.n) fun a => (code a).size := by
    have hn : PTime (fun a : Setting => enc a.Z.n) fun a => a.Z.n := PTree.self
    obtain ⟨_, bound, modulus⟩ := SmallIf.le_binary ((BTime.const 2).powNat hn)
    have each (a : Setting) (i : Fin 7) : sizes a i ≤ a.Z.n := by fin_cases i <;> simp [sizes, a.Z.le_n]
    have all : PSize (fun a : Setting => enc a.Z.n) sizes := .pi (.const _) <| PBound.size_enc_nat <|
      (PTime.pbound (n := fun p : Σ _ : Setting, Fin 7 => p.1.Z.n) PTree.self).of_le fun p => each p.1 p.2
    exact ((bound.of_le fun a => modulus a ⟨a.q⟩ (a.q_le.trans (Nat.pow_le_pow_right two_pos a.Z.le_n.2.1))).add all).add
      (.const 1)
  obtain ⟨hq, -, -, hD, hr, -, -, hn⟩ := known .self
  obtain ⟨e, reads, size, callable⟩ := exists_advice (e := code)
    (f := fun a (y : Fin a.Z.r → Binary (ZMod a.q)) => a.find fun i => (y i).val) (fun a => a.small.comp_proj (by fun_prop))
    hn.pbound (.arrow (.fin hr) (pspace_binaryZMod hq)) (.arrow (.fin hr) (pspace_coeff (hD.powConst 3).btime))
  exact ⟨e, known reads, callable, size.pull_of_size id short⟩

namespace Setting
variable (a : Setting)

/-- The `n ^ 5` entries that the algorithm reads. -/
abbrev Places : Type := Str (20 * a.Z.L)

/-- These entries, and the coins. -/
abbrev Input : Type := (a.Places → Binary (ZMod a.q)) × a.Z.AllCoins a.Places

/-- The first of the two circuits writes down the questions. -/
abbrev ask (v : a.Input) (k : a.Z.Calls) (i : Fin a.N₀) : Binary (ZMod a.q) := .mk (a.Z.ask (fun i => (v.1 i).val) v.2 k i)

/-- The second turns the answers into the output. -/
abbrev finish (v : a.Input × (a.Z.Calls → Fin a.N₀ → Coeff 1)) : a.Places → Coeff 1 :=
  a.Z.finish a.find (fun i => (v.1.1 i).val) v.1.2 v.2

/-- The calls, the coins and the gates of both circuits are polynomial in `n`. -/
theorem exists_circuits : ∃ c : ℕ, ∀ a : Setting, ∃ s₁ s₂, HasCirc a.ask s₁ ∧ HasCirc a.finish s₂ ∧
    Fintype.card a.Z.Calls + len (a.Z.AllCoins a.Places) + s₁ + s₂ ≤ a.Z.n ^ c := by
  obtain ⟨e, known, callable, short⟩ := exists_description
  have runs := listed_runs known
  have ⟨hq, hm, hN₀, hD, hr, hL, _, hn⟩ := known
  dsimp only at runs hq hm hN₀ hD hr hL hn
  have places : Listed e Places := .words (by ptime) <| (hn.pbound.pow 5).of_le fun a => by
    rw [a.Z.n_eq, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have calls : Listed e fun a => a.Z.Calls := by ptime
  have coins : PSpace e fun a => a.Z.AllCoins a.Places := by ptime
  have input : PSpace e Input := (PSpace.arrow places (pspace_binaryZMod hq)).prod coins
  have asks : PTime (ext e Input) fun p => p.1.ask p.2 := ptime_ask known
  have finishes : PTime (ext e fun a => a.Input × (a.Z.Calls → Fin a.N₀ → Coeff 1)) fun p => p.1.finish p.2 :=
    ptime_finish known places callable
  obtain ⟨s₁, poly₁, first⟩ := PTime.hasCirc (f := ask) asks input (.arrow calls (.arrow (.fin hN₀) (pspace_binaryZMod hq)))
  obtain ⟨s₂, poly₂, second⟩ := PTime.hasCirc (f := finish) finishes
    (input.prod (.arrow calls (.arrow (.fin hN₀) (.const _)))) (.arrow places (.const _))
  have all := (((PTime.fintypeCard calls).pbound.add coins.idx.pbound_card).add poly₁).add poly₂
  obtain ⟨c, total⟩ := (all.pull_of_size id short).exists_le_pow fun a => a.Z.le_n.1
  exact ⟨c, fun a => ⟨s₁ a, s₂ a, first a, second a, total a⟩⟩

end Setting

/-- **The size of the algorithm.** Run on `n ^ 5` given places of a list, it is a reduction with at most `n ^ c` calls, coins
and gates, for an absolute constant `c`, provided that lattice reduction takes at most `n` gates. -/
theorem algorithm_is_a_small_circuit : ∃ c : ℕ, ∀ (m N₀ q N : ℕ) [NeZero q] (Z : Sizes m N₀) (find : Z.Finder q)
    (place : Str (20 * Z.L) → Fin N), q ≤ 2 ^ m → HasCirc find Z.n →
      ∃ T : Reduction (Fin N → ZMod q) (Fin N → Coeff 1) (Fin N₀ → ZMod q) (Fin N₀ → Coeff 1),
        T.calls ≤ Z.n ^ c ∧ T.HasSize (Z.n ^ c) ∧
        ∀ S A, T.run S A = (Z.algorithm find S fun i => A (place i)).map fun x => Function.extend place x fun _ => 0 := by
  obtain ⟨c, circuits⟩ := Setting.exists_circuits
  refine ⟨c, fun m N₀ q N _ Z find place q_le small => ?_⟩
  obtain ⟨s₁, s₂, first, second, total⟩ := circuits ⟨m, N₀, q, Z, find, q_le, small⟩
  let Input := (Fin N → ZMod q) × Z.AllCoins (Str (20 * Z.L))
  have read : IsProj fun v : Input => (fun i => Binary.mk (v.1 (place i)), v.2) :=
    .prodMk (.pi fun i => isProj_binaryMk ((IsProj.apply (place i)).comp IsProj.id.fst)) IsProj.id.snd
  have unwrap : IsProj fun (y : Z.Calls → Fin N₀ → Binary (ZMod q)) k i => (y k i).val :=
    .pi fun k => .pi fun i => isProj_binaryVal ((IsProj.apply i).comp (IsProj.apply (δ := fun _ => Fin N₀ → _) k))
  have ask : HasCirc (fun v : Input => Z.ask (fun i => v.1 (place i)) v.2) s₁ := (unwrap.comp_circ (first.comp_proj read) :)
  have finish : HasCirc (fun v : Input × (Z.Calls → Fin N₀ → Coeff 1) =>
      Z.finish find (fun i => v.1.1 (place i)) v.1.2 v.2) s₂ :=
    have both := IsProj.id (α := Input × (Z.Calls → Fin N₀ → Coeff 1))
    (second.comp_proj ((read.comp both.fst).prodMk both.snd) :)
  have spread : IsProj fun x : Str (20 * Z.L) → Coeff 1 => Function.extend place x fun _ => 0 :=
    IsProj.extend place IsProj.id (.const fun _ => 0)
  obtain ⟨T, few, size, run⟩ := exists_reduction (fun A : Fin N → ZMod q => Z.ask fun i => A (place i))
    (fun A c x => Function.extend place (Z.finish find (fun i => A (place i)) c x) fun _ => 0)
    ask (spread.comp_circ finish :) total
  exact ⟨T, few, size, fun S A => by rw [run, Z.algorithm_eq]; rfl⟩

end NumberPartitioning.WorstCase
