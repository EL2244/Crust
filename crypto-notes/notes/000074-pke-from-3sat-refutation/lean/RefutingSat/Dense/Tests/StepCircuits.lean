import RefutingSat.Dense.Tests.Steps
import RefutingSat.Dense.Tests.Expansion

/-!
# Circuits that take a step, and that test whether steps rarely fail

There are polynomially many trees, so a circuit can try them all. There are far too many states to try them all, but a
short list of them shows the probability of failure for all systems at once.
-/

noncomputable section
namespace RefutingSat.Dense.Trees
open Complexity Cryptography Finset

variable {J P I T : Type} [Fintype J] [Fintype P] [Fintype I] {n N d M : ℕ} {W : Trees (Fin n) J P I T}

/-- Small circuits follow a given tree, when they are shown the layers and the state. -/
structure Traceable (W : Trees (Fin n) J P I T) (N d : ℕ) : Prop where
  fits (a t) : Easy N d fun p : (P → Layer (Fin n) J) × (I → Fin n) => W.Fits p.1 a p.2 t
  next (a t i) : Easy N d fun p : (P → Layer (Fin n) J) × (I → Fin n) => W.next p.1 a p.2 t i
  parity (a t) : Easy N d fun p : (P → Layer (Fin n) J) × (I → Fin n) => W.parity p.1 a t

theorem easy_slot {X : Type} [Bits X] (room : 8 * n ^ 3 ≤ N) (i : I) : Easy N d fun p : X × (I → Fin n) => p.2 i :=
  have := Nat.le_self_pow three_ne_zero n
  .fin ((IsProj.apply i).comp IsProj.id.snd) (by omega)

variable [NeZero n]

theorem easy_equation (room : 8 * n ^ 3 ≤ N) (node : P) (r : Fin n × J) :
    Easy N d fun H : P → Layer (Fin n) J => H node r :=
  .proj ((IsProj.apply r).comp (IsProj.apply node)) (card_equation_le.trans (by omega))
    (len_equation_le.trans (by omega))

theorem traceable_leaf (room : 8 * n ^ 3 ≤ N) (D : ℕ) : (leaf (Fin n) J D).Traceable N 1 := by
  have root (r) : Easy N 0 fun p : (Unit → Layer (Fin n) J) × (Fin D → Fin n) => p.1 () r :=
    (easy_equation room () r).comp_proj IsProj.id.fst
  refine ⟨fun a t => (easy_slot room t.2.1).map₂ (root (a, t.1)) fun u e => u = neighbor t.2.2 e, fun a t i => ?_,
    fun a t => ((root (a, t.1)).map (·.2.2)).mono⟩
  exact ((easy_slot room i).map₂ (root (a, t.1)) fun u e => if i = t.2.1 then neighbor (!t.2.2) e else u).congr
    fun p => Function.update_apply ..

theorem Traceable.join (h : W.Traceable N d) (room : 8 * n ^ 3 ≤ N) : W.join.Traceable N (d + 2) := by
  let X := (Option (P ⊕ P) → Layer (Fin n) J) × (I ⊕ I → Fin n)
  have root (r) : Easy N (d + 1) fun p : X => p.1 none r := (easy_equation room none r).comp_proj IsProj.id.fst
  have half (f : P → P ⊕ P) (g : I → I ⊕ I) : IsProj fun p : X => (fun q => p.1 (some (f q)), fun i => p.2 (g i)) :=
    .prodMk (.pi fun q => (IsProj.apply (some (f q))).comp IsProj.id.fst)
      (.pi fun i => (IsProj.apply (g i)).comp IsProj.id.snd)
  have l : IsProj fun p : X => (left p.1, p.2 ∘ .inl) := half .inl .inl
  have r : IsProj fun p : X => (right p.1, p.2 ∘ .inr) := half .inr .inr
  refine ⟨fun a t => ?_, fun a t i => ?_, fun a t => ?_⟩
  · exact ((root (a, t.1)).bind fun e => ((h.fits e.1 t.2.1).comp_proj l).map₂ ((h.fits e.2.1 t.2.2).comp_proj r) And :)
  · rcases i with i | i
    · exact ((root (a, t.1)).bind fun e => ((h.next e.1 t.2.1 i).comp_proj l).mono d.le_succ :)
    · exact ((root (a, t.1)).bind fun e => ((h.next e.2.1 t.2.2 i).comp_proj r).mono d.le_succ :)
  · exact ((root (a, t.1)).bind fun e =>
      ((h.parity e.1 t.2.1).comp_proj l).map₂ ((h.parity e.2.1 t.2.2).comp_proj r) (e.2.2 + · + ·) :)

variable [Fintype T] [NeZero M] (h : W.Traceable N d) (room : 8 * n ^ 3 ≤ N) (few_slots : Fintype.card I ≤ N)
  (few_trees : Fintype.card T ≤ N)
include h room few_slots few_trees

omit [NeZero n] in
theorem Traceable.choice (a : Fin n) :
    Sampled (Easy N (d + 13)) fun p : (P → Layer (Fin n) J) × (I → Fin n) => W.choice M p.1 a p.2 := by
  classical
  have cube := Nat.le_self_pow three_ne_zero n
  have few : Easy N (d + 3) fun p : (P → Layer (Fin n) J) × (I → Fin n) => W.count p.1 a p.2 ≤ M :=
    ((Easy.card (s := univ) few_trees fun t _ => h.fits a t).map (· ≤ M)).of_iff fun p => by
      simp only [count, indicator, sum_boole, Nat.cast_le]
  refine sampled_draw few_trees fun t => ?_
  have moved := (Cheap.proj IsProj.id.fst).pair <| Cheap.pi (f := fun p : (P → Layer (Fin n) J) × (I → Fin n) =>
    W.next p.1 a p.2 t) few_slots fun i => (h.next a t i).cheap ((Spectral.len_fin_le n).trans (by omega))
  exact (h.fits a t).mono.map₃ few.mono (few.comp moved) (· ∧ · ∧ ·)

variable (short : len (P → Layer (Fin n) J) ≤ N)
include short

/-- A small circuit with coins draws an equation or takes a step. -/
theorem Traceable.explicit [Nonempty P] [Nonempty J] {d' : ℕ} (deep : d + 14 ≤ d') : Explicit N d' (W.system M) where
  short := short
  few_variables := (Nat.le_self_pow three_ne_zero n).trans (by omega)
  few_slots := few_slots
  equation a := .of_coins (unif (P × J)) fun r => easy_equation room r.1 (a, r.2)
  step a := (h.choice room few_slots few_trees a).map fun f easy => by
    refine ⟨fun i => ?_, ?_⟩
    · refine (easy.bind (g := fun o p => (o.elim (p.2, (0 : F2)) fun t => (W.next p.1 a p.2 t, W.parity p.1 a t)).1 i)
        ?_).mono deep
      rintro (_ | t)
      exacts [easy_slot room i, (h.next a t i).mono]
    · refine (easy.bind (g := fun o p => (o.elim (p.2, (0 : F2)) fun t => (W.next p.1 a p.2 t, W.parity p.1 a t)).2)
        ?_).mono deep
      rintro (_ | t)
      exacts [.const 0, (h.parity a t).mono]

/-- The test for the condition (Steps). -/
theorem Traceable.exists_failure_test {γ : ℝ} (γ_pos : 0 < γ) (fine : 2 ≤ γ * N)
    (rare : (unif _).ex (W.failure M) ≤ γ / 100) :
    ∃ Test : (P → Layer (Fin n) J) → Prop, Easy N (d + 19) Test ∧ (unif _).pr (¬Test ·) ≤ 1 / 50 ∧
      ∀ H, Test H → W.failure M H ≤ γ := by
  have pos : 0 < N := lt_of_lt_of_le (by have := Nat.pow_pos (n := 3) (NeZero.pos n); omega) room
  let fails (H : P → Layer (Fin n) J) : Law Prop :=
    (unif (Fin n)).bind fun a => (unif (I → Fin n)).bind fun S => (W.choice M H a S).map (· = none)
  have sampled : Sampled (Easy N (d + 13)) fails := .coins _ fun a _ => .coins _ fun S _ =>
    ((h.choice room few_slots few_trees a).comp (R := Easy N (d + 13)) (fun H => (H, S)) fun f easy =>
      easy.comp_proj (.prodMk .id (.const S))).map fun f easy => easy.map (· = none)
  obtain ⟨A, easy, separates⟩ := sampled.exists_separator short pos (γ / 2)
  have eq (H) : (fails H).pr id = W.failure M H := rfl
  simp only [eq] at separates
  refine ⟨(¬A ·), easy.map Not, ?_, fun H passes => ?_⟩
  · refine (Law.pr_mono _ fun H rejected => (separates H).2 (not_not.1 rejected)).trans ((Law.pr_gt_le _
      (fun H => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) (half_pos γ_pos)).trans ?_)
    exact (div_le_iff₀ (half_pos γ_pos)).2 (rare.trans (by linarith))
  · have : 1 / N ≤ γ / 2 := (div_le_iff₀ (Nat.cast_pos.2 pos)).2 (by linarith)
    linarith [not_le.1 (mt (separates H).1 passes)]

end RefutingSat.Dense.Trees
