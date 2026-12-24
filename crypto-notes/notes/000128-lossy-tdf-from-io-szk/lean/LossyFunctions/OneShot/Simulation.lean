import LossyFunctions.Hybrids.Observers

/-!
# Experiments that a reduction can repeat

An observer is a number that a reduction can estimate. One step of the security proof for one-shot signatures looks at
the outcomes of many runs of the attacker together, and so it needs the same notion for a random outcome.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

variable [Regime] {s t : Scale} {K X Y Z : Index → Type} {m : Index → ℕ}

/-- To compare two double averages, fix the inner outcome. -/
theorem Near.ex_inner {μ : ∀ i, Law (X i)} {ν : ∀ i, Law (Y i)} {φ ψ : ∀ i, X i → Y i → ℝ}
    (h : ∀ y : ∀ i, Y i, (fun i => (μ i).ex fun x => φ i x (y i)) ~[s] fun i => (μ i).ex fun x => ψ i x (y i)) :
    (fun i => (μ i).ex fun x => (ν i).ex (φ i x)) ~[s] fun i => (μ i).ex fun x => (ν i).ex (ψ i x) :=
  (Near.ex ν (φ := fun i y => (μ i).ex (φ i · y)) (ψ := fun i y => (μ i).ex (ψ i · y)) h).congr
    (fun _ => Law.ex_comm _ _ _) fun _ => Law.ex_comm _ _ _

variable [Attackers] [∀ i, Bits (K i)] [∀ i, Bits (X i)] [∀ i, Bits (Y i)] [∀ i, Bits (Z i)]

/-- Given `k`, an attacker can sample something that passes for `μ k`. -/
def Simulable (s : Scale) (μ : ∀ i, K i → Law (X i)) : Prop :=
  ∃ B : ∀ i, K i → Law (X i), Feasible B ∧ ∀ k : ∀ i, K i, Hidden s (fun i => μ i (k i)) fun i => B i (k i)

/-- The outcome of `A` can be sampled on any table that a small circuit computes from a given key. -/
def Experiment (s : Scale) (A : ∀ i, (X i → Y i) → Law (Z i)) : Prop :=
  ∀ {K : Index → Type} [∀ i, Bits (K i)] [∀ i, Data (K i)] (g : ∀ i, K i → X i → Y i), Small₂ s g →
    Simulable s fun i k => A i (g i k)

theorem Simulable.mono {μ : ∀ i, K i → Law (X i)} (h : Simulable t μ) (le : s ≤ t) : Simulable s μ :=
  h.imp fun _ h => ⟨h.1, fun k A hA => (h.2 k A hA).mono le⟩

variable [∀ i, Data (K i)] [∀ i, Data (X i)] [∀ i, Data (Y i)]

theorem Hidden.of_means {μ ν : ∀ i, Law (X i)}
    (h : ∀ φ : ∀ i, X i → ℝ, Estimable s φ → (fun i => (μ i).ex (φ i)) ~[s] fun i => (ν i).ex (φ i)) : Hidden s μ ν :=
  fun _ hA => h _ (Estimable.pr (E := fun _ _ b => b = true) hA (by small [hA.dom]))

/-- Independent samples are replaced one at a time. -/
theorem Hidden.iid {μ ν : ∀ i, Law (X i)} (h : Hidden s μ ν) (hX : Short ⊤ X) (hm : Poly ⊤ m) :
    Hidden s (fun i => (μ i).iid (Fin (m i))) fun i => (ν i).iid (Fin (m i)) := by
  refine .of_means fun φ hφ => ?_
  let H (i j) (l : Fin (m i)) : Law (X i) := if l.val < j then ν i else μ i
  have resample (i j) (hj : j < m i) (ρ : Law (X i)) (H' : Fin (m i) → Law (X i))
      (e : ∀ l, H' l = if l.val = j then ρ else H i j l) :
      (Law.pi H').ex (φ i) = (Law.pi (H i j)).ex fun v => ρ.ex fun x => φ i fun l => if l.val = j then x else v l := by
    have upd {α : Type} (v : Fin (m i) → α) (x : α) : update v ⟨j, hj⟩ x = fun l => if l.val = j then x else v l :=
      funext fun l => by simp [update_apply, Fin.ext_iff]
    rw [(funext e).trans (upd _ _).symm, Law.pi_update]
    simp only [Law.ex_bind, Law.ex_map, upd]
  refine (Near.chain (fun i j => (Law.pi (H i j)).ex (φ i)) (.of_poly hm) fun j hj => ?_).congr (by simp [H])
    (by simp [H])
  refine (Near.ex (fun i => Law.pi (H i (j i)))
    (φ := fun i v => (μ i).ex fun x => φ i fun l => if l.val = j i then x else v l)
    (ψ := fun i v => (ν i).ex fun x => φ i fun l => if l.val = j i then x else v l)
    fun v => h.ex (hφ.comp (fun i x l => if l.val = j i then x else v i l) (by small))).of_sub_eq
      (hj.mono fun i hj => ?_)
  rw [← resample i _ hj (μ i) (H i (j i)), ← resample i _ hj (ν i) (H i (j i + 1))] <;>
    exact fun l => by simp only [H]; split_ifs <;> first | rfl | omega

namespace Simulable
variable {μ : ∀ i, K i → Law (X i)}

theorem bind (h : Simulable s μ) {A : ∀ i, K i → X i → Law (Y i)} (hA : Feasible fun i (p : K i × X i) => A i p.1 p.2) :
    Simulable s fun i k => (μ i k).bind (A i k) := by
  obtain ⟨B, hB, same⟩ := h
  have := hA.dom
  have := hA.cod
  refine ⟨_, Attackers.Feasible.bind hB hA, fun k => .of_means fun φ hφ =>
    (same k).ex (φ := fun i x => (A i (k i) x).ex (φ i)) ?_⟩
  exact .ex (φ := fun i _ => φ i) (Attackers.Feasible.comp (f := fun i x => (k i, x)) hA (by small))
    (hφ.comp (fun i (p : X i × Y i) => p.2) (by small))

theorem map (h : Simulable s μ) {f : ∀ i, K i → X i → Y i} (hf : Small₂ ⊤ f) :
    Simulable s fun i k => (μ i k).map (f i k) :=
  h.bind (A := fun i k x => Law.pure (f i k x)) (Small.feasible hf)

/-- Part of the key may be drawn by the experiment. -/
theorem average [∀ i, Coins (Z i)] {μ : ∀ i, K i → Z i → Law (X i)}
    (h : Simulable s fun i (p : K i × Z i) => μ i p.1 p.2) :
    Simulable s fun i k => (unif (Z i)).bind (μ i k) := by
  obtain ⟨B, hB, same⟩ := h
  have := hB.dom
  have coins : Feasible fun i (_ : K i) => unif (Z i) := by
    simpa using Small.feasible_law (f := fun i (_ : K i) (z : Z i) => z) (by small)
  exact ⟨_, Attackers.bind coins hB, fun k => .of_means fun φ hφ =>
    Near.ex (fun i => unif (Z i)) (φ := fun i z => (μ i (k i) z).ex (φ i)) (ψ := fun i z => (B i (k i, z)).ex (φ i))
      fun z => (same fun i => (k i, z i)).ex hφ⟩

theorem iid (h : Simulable s μ) (hm : Poly ⊤ m) : Simulable s fun i k => (μ i k).iid (Fin (m i)) :=
  h.elim fun _ h => ⟨_, Attackers.iid h.1 hm, fun k => (h.2 k).iid h.1.cod hm⟩

theorem pr (h : Simulable s μ) {E : ∀ i, X i → Prop} (hE : Small ⊤ E) : Estimable s fun i k => (μ i k).pr (E i) := by
  obtain ⟨B, hB, same⟩ := h
  have := hB.dom
  exact (Estimable.pr (E := fun i _ => E i) hB (by small)).of_near fun k => (same k).ex (.indicator hE)

end Simulable

end LossyFunctions
