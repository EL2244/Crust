import DecodingToLWE.Attackers.Mixtures
import DecodingToLWE.Attackers.Model

/-! # Circuits that call an attacker (Lemma 13.3)

A reduction is a Boolean circuit that may use random advice and may run attackers on strings that it has computed. Such a
circuit is itself a mixture of attackers of the same kind, at a quadratic cost in size.

Composing two quantum circuits costs a gate for each wire between them. In the circuits of this file wires are free, so they
can be composed any number of times, and the wires are paid for once, at the end. -/

noncomputable section
namespace DecodingToLWE.Attackers
open Complexity Cryptography

/-- `𝒜.Runs f c`: the randomized map `f` is computed at cost `c` by a circuit with random advice that calls attackers of the
kind `𝒜`. A call computes a string `g x`, runs an attacker `A` on it, and goes on with the input and the answer. -/
inductive Runs (𝒜 : Attackers) {Y : Type} [Bits Y] : {X : Type} → [Bits X] → (X → Law Y) → ℕ → Prop
  | wires {X : Type} [Bits X] {g : X → Y} {c : ℕ} : IsProj g → Runs 𝒜 (fun x => .pure (g x)) c
  | call {X U V : Type} [Bits X] [Bits U] [Bits V] {g : X → U} {A : U → Law V} {rest : X × V → Law Y} {s t c d : ℕ} :
      HasCirc g s → 𝒜.Computes A t → Runs 𝒜 rest c → s + t + len U + len V + c < d →
      Runs 𝒜 (fun x => (A (g x)).bind fun v => rest (x, v)) d
  | advice {X Ω : Type} [Bits X] (ρ : Law Ω) {f : Ω → X → Law Y} {c : ℕ} :
      (∀ ω, Runs 𝒜 (f ω) c) → Runs 𝒜 (fun x => ρ.bind fun ω => f ω x) c

namespace Runs
variable {𝒜 : Attackers} {X Y Z : Type} [Bits X] [Bits Y] [Bits Z] {f : X → Law Y} {c d s t : ℕ}

theorem congr {g : X → Law Y} (h : 𝒜.Runs f c) (same : ∀ x, g x = f x) : 𝒜.Runs g c := funext same ▸ h

theorem mono (h : 𝒜.Runs f c) (le : c ≤ d) : 𝒜.Runs f d := by
  induction h with
  | wires hg => exact .wires hg
  | call hg hA rest cost => exact .call hg hA rest (cost.trans_le le)
  | advice ρ _ ih => exact .advice ρ fun ω => ih ω le

/-- Rewiring the input is free. -/
theorem comp_proj (h : 𝒜.Runs f c) {π : Z → X} (hπ : IsProj π) : 𝒜.Runs (fun z => f (π z)) c := by
  induction h generalizing Z with
  | wires hg => exact .wires (hg.comp hπ)
  | call hg hA _ cost ih =>
    exact (Runs.call (hg.comp_proj hπ) hA (ih ((hπ.comp IsProj.id.fst).prodMk IsProj.id.snd)) cost :)
  | advice ρ _ ih => exact .advice ρ fun ω => ih ω hπ

/-- One circuit after another, where the second also sees the input. The costs add. -/
theorem bind (h : 𝒜.Runs f c) {k : X × Y → Law Z} (hk : 𝒜.Runs k d) :
    𝒜.Runs (fun x => (f x).bind fun y => k (x, y)) (c + d) := by
  induction h with
  | wires hg => exact (hk.comp_proj (IsProj.id.prodMk hg)).mono (Nat.le_add_left _ _)
  | call hg hA _ cost ih =>
    have rest := ih (hk.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd))
    exact (Runs.call hg hA rest (by omega)).congr fun _ => rfl
  | advice ρ _ ih => exact (Runs.advice ρ fun ω => ih ω hk :)

/-- Rewiring the output is free. -/
theorem map_proj (h : 𝒜.Runs f c) {π : X × Y → Z} (hπ : IsProj π) : 𝒜.Runs (fun x => (f x).map fun y => π (x, y)) c :=
  h.bind (.wires (c := 0) hπ)

/-- A single call. -/
theorem of_call {g : X → Z} {A : Z → Law Y} (hg : HasCirc g s) (hA : 𝒜.Computes A t) :
    𝒜.Runs (fun x => A (g x)) (s + t + len Z + len Y + 1) :=
  (Runs.call hg hA (.wires (c := 0) IsProj.id.snd) (Nat.lt_succ_self _) :)

/-- A Boolean circuit without calls. -/
theorem of_circ {g : X → Y} (hg : HasCirc g s) : 𝒜.Runs (fun x => .pure (g x)) (s + 2 * len Y + 1) :=
  (of_call hg Computes.id).mono (by omega)

/-- Advice with any distribution is free. -/
theorem draw (ρ : Law Y) : 𝒜.Runs (fun _ : X => ρ) 0 := (Runs.advice ρ fun y => .wires (IsProj.const (α := X) y) :)

/-- Two independent runs on one input. -/
theorem prod {g : X → Law Z} (hf : 𝒜.Runs f c) (hg : 𝒜.Runs g d) : 𝒜.Runs (fun x => (f x).prod (g x)) (c + d) :=
  (hf.bind ((hg.comp_proj IsProj.id.fst).map_proj (IsProj.id.fst.snd.prodMk IsProj.id.snd)) :)

/-- Any number of independent runs. They fill a blank array, one entry at a time. -/
theorem pi {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Bits (T i)] [Nonempty X] {k : ∀ i, X → Law (T i)} {c : ι → ℕ}
    (h : ∀ i, 𝒜.Runs (k i) (c i)) : 𝒜.Runs (fun x => Law.pi fun i => k i x) (∑ i, c i) := by
  classical
  have blank (i : ι) : T i := (k i (Classical.arbitrary X)).nonempty.some
  suffices some : ∀ s : Finset ι, 𝒜.Runs (fun x => Law.pi fun i => if i ∈ s then k i x else .pure (blank i)) (∑ i ∈ s, c i) by
    simpa using some Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Runs.wires (𝒜 := 𝒜) (c := 0) (IsProj.const (α := X) blank)
  | insert j s new ih =>
    have fill := ((h j).comp_proj (IsProj.id (α := X × ∀ i, T i)).fst).map_proj
      (π := fun p => Function.update p.1.2 j p.2) (by fun_prop)
    rw [Finset.sum_insert new, add_comm]
    refine (ih.bind fill).congr fun x => Eq.trans (congrArg Law.pi (funext fun i => ?_)) (Law.pi_update _ j (k j x))
    by_cases e : i = j
    · subst e; simp
    · simp [e]

/-- **Lemma 13.3.** Once its advice is fixed, such a circuit is a single attacker of the same kind. -/
theorem mixture (h : 𝒜.Runs f c) {S : ℕ} (size : 2000 * (c * (len X + c) + len Y) ≤ S) : MixtureOf (𝒜.Computes · S) f := by
  induction h generalizing S with
  | wires hg => exact .single ((Computes.of_circ (hg.hasCirc (s := 0))).mono (by omega))
  | @call X U V _ _ _ g A rest s t c d hg hA _ cost ih =>
    obtain ⟨ρ, law⟩ := ih le_rfl
    have shorter : c * (len (X × V) + c) + (len X + d) ≤ d * (len X + d) :=
      calc _ ≤ c * (len X + d) + (len X + d) := by gcongr c * ?_ + _; rw [len_prod]; omega
        _ ≤ _ := by rw [← add_one_mul]; gcongr; omega
    refine ⟨ρ.map fun B => ⟨_, (((Computes.of_circ hg).comp hA).bind B.2).mono (by omega)⟩, fun x => ?_⟩
    simp only [law]
    exact Law.bind_comm _ _ _
  | advice ρ _ ih => exact .mix ρ fun ω => ih ω size

end Runs
end DecodingToLWE.Attackers
