import DecodingToLWE.Attackers.Basic
import DecodingToLWE.Attackers.Cells
import DecodingToLWE.Preliminaries.LargeNumbers
import Shared.Cryptography.Noise.Circuits

/-! # Two standard arguments, for any kind of attackers

Section 12 uses them: the hybrid argument over several secrets, and the remark that finding a solution which can be checked is a
way of distinguishing. -/

noncomputable section
namespace DecodingToLWE
open Classical Complexity Cryptography
open Fintype (card)
variable {𝒜 : Attackers} {X Y Ω : Type} [Bits X] [Bits Y] {S S' t v K : ℕ} {δ η : ℝ}

/-- Arithmetic with a small modulus is done by tables. -/
theorem ringCirc_small (q : ℕ) [NeZero q] : RingCirc (ZMod q) (4 * q ^ 2 * len (ZMod q)) := by
  have := (UnarySize.zmod q).faithful
  simpa only [ZMod.card] using ringCirc_table (ZMod q)

namespace Attackers.Indist

/-- If `g ω a` looks like a sample of `ν` given `a`, then so do its values for many independent secrets `ω`. -/
theorem iid_given {A : Law X} {ρ : Law Ω} {g : Ω → X → Y} {ν : Law Y} (ι : Type) [Fintype ι]
    (h : 𝒜.Indist (A.bind fun a => (ρ.map (g · a)).map (a, ·)) (A.prod ν) S δ) (circuit : ∀ ω, HasCirc (g ω) t)
    (size : S' + 2000 * (card ι * t + len (X × (ι → Y))) ≤ S) :
    𝒜.Indist (A.bind fun a => ((ρ.map (g · a)).iid ι).map (a, ·)) (A.prod (ν.iid ι)) S' (card ι * δ) := by
  let mix (s : Finset ι) (a : X) (i : ι) : Law Y := if i ∈ s then ρ.map (g · a) else ν
  suffices hybrid : ∀ s, 𝒜.Indist (A.bind fun a => (Law.pi (mix s a)).map (a, ·)) (A.prod (ν.iid ι)) S' (s.card * δ) by
    simpa only [mix, Finset.mem_univ, ite_true, Finset.card_univ] using hybrid Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [mix, Finset.notMem_empty, ite_false]; exact (refl _).mono le_rfl (by simp)
  | insert j s new ih =>
    -- The reduction puts its challenge in place `j` and fills the other places from its advice `ξ`.
    let others (ξ : ι → Ω × Y) (a : X) (i : ι) : Y := if i ∈ s then g (ξ i).1 a else (ξ i).2
    let plant (ξ : ι → Ω × Y) (p : X × Y) := (p.1, Function.update (others ξ p.1) j p.2)
    have drawn (a : X) : Law.pi (mix s a) = ((ρ.prod ν).iid ι).map (others · a) := by
      refine Eq.trans (congrArg Law.pi (funext fun i => Law.ext' fun φ => ?_))
        (Law.pi_map (fun _ => ρ.prod ν) fun i (p : Ω × Y) => if i ∈ s then g p.1 a else p.2)
      by_cases m : i ∈ s <;> simp [mix, m, Law.ex_prod]
    have planted (τ : X → Law Y) : (((ρ.prod ν).iid ι).bind fun ξ => (A.bind fun a => (τ a).map (a, ·)).map (plant ξ))
        = A.bind fun a => (Law.pi (Function.update (mix s a) j (τ a))).map (a, ·) := by
      simp only [Law.pi_update, drawn]
      exact Law.ext' fun φ => Law.ex_comm _ A fun ξ a => (τ a).ex fun y => φ (plant ξ (a, y))
    have small (ξ : ι → Ω × Y) : HasCirc (plant ξ) (0 + card ι * t) := by
      refine IsProj.id.fst.hasCirc.prodMk (.pi_const fun i => ?_)
      by_cases e : i = j
      · simpa [e] using (IsProj.id (α := X × Y)).snd.hasCirc (s := t)
      by_cases m : i ∈ s
      · simpa [others, e, m] using (circuit (ξ i).1).comp_proj (IsProj.id (α := X × Y)).fst
      · simpa [others, e, m] using (IsProj.const (α := X × Y) (ξ i).2).hasCirc (s := t)
    have step := (bind ((ρ.prod ν).iid ι) fun ξ => h.map (S' := S') (small ξ) (by omega)).congr
      (planted fun a => ρ.map (g · a)) (planted fun _ => ν)
    have after (a : X) : Function.update (mix s a) j (ρ.map (g · a)) = mix (insert j s) a :=
      funext fun i => by by_cases e : i = j <;> simp [mix, e]
    have before (a : X) : Function.update (mix s a) j ν = mix s a := funext fun i => by by_cases e : i = j <;> simp [mix, e, new]
    simp only [after, before] at step
    exact (step.trans ih).mono le_rfl (by rw [Finset.card_insert_of_notMem new]; push_cast; linarith)

/-- Let a small circuit accept every planted solution, and let instances from `ν` rarely have any solution that it accepts. If
planted instances look like those from `ν`, then their solutions are hard to find. -/
theorem unpredictable [Layout Y] {μ : Law (X × Y)} {ν : Law X} (h : 𝒜.Indist (μ.map Prod.fst) ν (K ^ 30) δ)
    (output : UnarySize Y t) {Accepts : X × Y → Prop} (checker : Decides Accepts v) (complete : ∀ p ∈ μ.support, Accepts p)
    (sound : (ν.pr fun x => ∃ y, Accepts (x, y)) ≤ η) (two : 2 ≤ K) (hX : len X ≤ K) (ht : t ≤ K) (hv : v ≤ K) :
    𝒜.Unpredictable μ K (δ + η) := by
  refine unpredictable_of_bits fun A hA => ?_
  obtain ⟨decode, decoder, decodes⟩ := output.repair ht (r := fun j (v : Idx Y → F2) => v j) fun j => .apply j
  obtain ⟨check, circuit, checks⟩ := checker
  have := output.len_le.trans ht
  let D (x : X) : Law F2 := (A x).map fun r => check (x, decode r)
  have last := circuit.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk ((HasCirc.of_bits decoder).comp_proj IsProj.id.snd))
  have bound := indist_iff.1 h D ((hA.bind (.of_circ last)).mono (by rw [len_fun, card_idx, len_F2]; poly))
  have real : (μ.ex fun p => (A p.1).pr (· = bits p.2)) ≤ ((μ.map Prod.fst).bind D).pr (· = 1) :=
    μ.ex_mono_support fun p hp => (A p.1).pr_mono (E' := fun r => check (p.1, decode r) = 1) fun r e => by
      rw [decodes r p.2 (congrFun e)]; exact (checks p).1 (complete p hp)
  have random : (ν.bind D).pr (· = 1) ≤ ν.pr fun x => ∃ y, Accepts (x, y) := ν.ex_mono fun x => by
    by_cases solvable : ∃ y, Accepts (x, y)
    · exact ((D x).pr_le_one _).trans (ite_eq_left solvable).ge
    · exact ((A x).pr_eq_zero fun r e => solvable ⟨decode r, (checks _).2 e⟩).trans_le (ite_eq_right solvable).ge
  linarith [(abs_le.1 bound).2]

end Attackers.Indist
end DecodingToLWE
