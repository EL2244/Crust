import PlantedXor.Hybrids.Reduction
import Shared.Cryptography.Efficient

/-! # A sequence of hybrids fools circuits

The coins of a reduction are fixed at their best value, and what remains is a circuit of polynomial size. -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography

variable {α : Type} {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Coded (Y a)]
  [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))]

/-- An efficient randomized map costs a circuit polynomially many gates. -/
theorem exists_size_of_sampled {e : α → Tree} {f : ∀ a, X a → Law (Y a)} {k : α → ℕ}
    (hf : PApprox (ext e X) fun p => f p.1 p.2) (hX : PSpace e X) (short : Bounded e X) (hY : PSpace e Y)
    (hk : PTime e k) : ∃ s, PBound e s ∧ ∀ a S ε (μ ν : Law (X a)), μ ≈[S + s a, ε] ν →
      μ.bind (f a) ≈[S, 1 / 2 ^ k a + ε + 1 / 2 ^ k a] ν.bind (f a) := by
  obtain ⟨f', hf', close⟩ := hf.exists_sample hk.weaken
  obtain ⟨r, g, hr, hg, eq⟩ := PSample.common (X := X) (Z := fun a _ => Y a) (f := fun a x => f' ⟨a, x⟩) hf' short
  obtain ⟨s, hs, circuit⟩ := PTime.hasCirc (e := ext e fun a => Str (r a)) (X := fun p => X p.1) (Y := fun p => Y p.1)
    (f := fun p x => g p.1 x p.2) (by ptime) (hX.pull _ ptree_ext) (hY.pull _ ptree_ext)
  obtain ⟨b, hb, le⟩ := hs.exists_forall_le (by ptime)
  refine ⟨b, hb, fun a S ε μ ν h => ?_⟩
  have coins (π : Law (X a)) :
      Close (1 / 2 ^ k a) ((unif (Str (r a))).bind fun ρ => π.map fun x => g a x ρ) (π.bind (f a)) := by
    have swap : ((unif (Str (r a))).bind fun ρ => π.map fun x => g a x ρ) = π.bind fun x => f' ⟨a, x⟩ :=
      (Law.bind_comm _ _ _).trans (Law.bind_congr _ fun x => (eq a x).symm)
    exact swap ▸ Close.bind π fun x => close ⟨a, x⟩
  exact ((coins μ).symm.indist.trans
    (Indist.bind _ fun ρ => h.map (circuit ⟨a, ρ⟩) (Nat.add_le_add_left (le ⟨a, ρ⟩) S))).trans (coins ν).indist

variable {D : ℕ} [Setting D α]

/-- Where planted XOR is hard for slightly larger circuits, a circuit fails after each of the reductions. -/
theorem Reduction.exists_size (R : Reduction Y) (hY : PSpace code Y) : ∃ s, PBound code s ∧ ∀ a S ε, 1 / 2 ^ q a ≤ ε →
    DecisionHard (q a ^ R.w) (strings R.w a) (summands R.w a) (S + s a) ε →
      ∀ A : Y a → F2, HasCirc A S → R.Fails a (fun y => if A y = 1 then 1 else 0) (3 * ε) := by
  have run := R.sampled
  have instances : PSpace code fun a : α => Instance (q a ^ R.w) (strings R.w a) := by ptime [PSpace.matrix]
  obtain ⟨s, hs, indist⟩ := exists_size_of_sampled (e := ext code fun a => Fin (R.count a))
    (f := fun p H => R.run p.1 p.2 H) (k := fun p => q p.1) (by fast) (instances.pull _ ptree_ext)
    (instances.bounded.pull _ ptree_ext) (hY.pull _ ptree_ext) ptime_q.weaken
  obtain ⟨b, hb, le⟩ := hs.exists_forall_le (Listed.fin R.ptime_count).bounded
  refine ⟨b, hb, fun a S ε floor hard A small i => ?_⟩
  have fooled := indist ⟨a, i⟩ S ε _ _ (Indist.mono hard (Nat.add_le_add_left (le ⟨a, i⟩) S) le_rfl) A small
  rw [Law.pr_eq, Law.pr_eq] at fooled
  exact fooled.trans (by dsimp only; linarith)

theorem exists_common_bound {I : Type*} {e : α → Tree} {s : I → α → ℕ} (h : ∀ i, PBound e (s i)) :
    ∀ l : List I, ∃ b, PBound e b ∧ ∀ i ∈ l, ∀ a, s i a ≤ b a
  | [] => ⟨_, .const 0, by simp⟩
  | i :: l =>
    let ⟨_, hb, le⟩ := exists_common_bound h l
    ⟨_, (h i).add hb, List.forall_mem_cons.2
      ⟨fun _ => Nat.le_add_right _ _, fun j mem a => (le j mem a).trans (Nat.le_add_left _ _)⟩⟩

/-- **The two ends of a sequence of hybrids are indistinguishable for circuits,** if planted XOR is hard at the
admissible lengths. The loss `N` in size and in advantage is polynomial. -/
theorem Hybrid.indist {μ ν : ∀ a, Law (Y a)} (h : μ ≈ₕ ν) (hY : PSpace code Y) :
    ∃ N : α → ℕ, PBound code N ∧ ∀ a S ε, 1 / 2 ^ q a ≤ ε →
      (∀ w, Admissible α w → DecisionHard (q a ^ w) (strings w a) (summands w a) (S + N a) ε) →
        μ a ≈[S, N a * ε] ν a := by
  obtain ⟨Rs, N, hN, bound⟩ := Hybrid.exists_reductions h
  choose s hs fails using fun R : Reduction Y => R.exists_size hY
  obtain ⟨b, hb, le⟩ := exists_common_bound hs Rs
  refine ⟨_, (hN.mul (.const 3)).add hb, fun a S ε floor hard A small => ?_⟩
  have pos : 0 ≤ ε := le_trans (by positivity) floor
  rw [Law.pr_eq, Law.pr_eq]
  refine (bound a (fun y => if A y = 1 then 1 else 0) (3 * ε) (fun _ => by split_ifs <;> norm_num)
    (fun _ => by split_ifs <;> norm_num) (by linarith) fun R mem => fails R a S ε floor ?_ A small).trans ?_
  · exact Indist.mono (hard R.w R.admissible) (by have := le R mem a; omega) le_rfl
  · push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (b a)) pos]

end PlantedXor
