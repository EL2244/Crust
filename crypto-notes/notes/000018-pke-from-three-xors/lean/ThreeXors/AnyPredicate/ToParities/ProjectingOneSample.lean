import ThreeXors.AnyPredicate.ToParities.RejectionSampling

/-! # From one sample to a noisy parity

A sample is accepted if all its positions outside the chosen inputs lie in a set H, and those positions are then omitted
(`projectSample`). If the predicate projects to a noisy parity and the key is balanced on H, then an accepted sample
becomes exactly a sample of that noisy parity (`projectSample_is_parity`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

variable {u k r : ℕ} {T T' N : Type} [Finite T] [Nonempty T] [Finite T'] [Nonempty T'] [Finite N] [Nonempty N]

/-- One trial of rejection sampling, on a sample with positions a and output y. It is accepted if the positions outside
the inputs e lie in H. Its value consists of the positions at e and the output, passed through g with the fresh coin
t. -/
def projectSample (e : Fin (r + 1) ↪ Fin k) (g : F2 → T' → F2) (H : V u → Prop) (t : T') (a : Hyperedge u k) (y : F2) :
    F2 × Hyperedge u (r + 1) × F2 :=
  (if ∀ i, (∃ j, e j = i) ∨ H (a i) then 1 else 0, fun j => a (e j), g y t)

theorem projectSample_accepts_iff {e : Fin (r + 1) ↪ Fin k} {g : F2 → T' → F2} {H : V u → Prop} {t : T'}
    {a : Hyperedge u k} {y : F2} :
    (projectSample e g H t a y).1 = 1 ↔ ∀ i, (∃ j, e j = i) ∨ H (a i) := by
  unfold projectSample
  by_cases c : ∀ i, (∃ j, e j = i) ∨ H (a i)
  · simp only [ite_eq_left c]; exact ⟨fun _ => c, fun _ => trivial⟩
  · simp only [ite_eq_right c]; exact ⟨fun z => absurd z (by decide), fun z => absurd z c⟩

/-- A condition that does not depend on the outcome multiplies a probability by 1 or 0. -/
theorem pr_const_and_eq_mul {Ω : Type} (μ : Law Ω) (c : Prop) (E : Ω → Prop) :
    (μ.pr fun a => c ∧ E a) = μ.pr E * if c then 1 else 0 := by
  by_cases h : c
  · rw [ite_eq_left h, mul_one]; exact congrArg _ (funext fun a => propext ⟨fun z => z.2, fun z => ⟨h, z⟩⟩)
  · rw [ite_eq_right h, mul_zero, Law.pr_eq]
    exact (congrArg μ.ex (funext fun a => ite_eq_right fun z => h z.1)).trans (μ.ex_const 0)

/-- Conditioned on acceptance, the value is exactly a sample of the noisy parity. The reason is that the omitted
positions are uniform in H, so their key bits are uniform. -/
theorem projectSample_is_parity {P : V k → T → F2} {e : Fin (r + 1) ↪ Fin k} {g : F2 → T' → F2} {ν : N → F2}
    {H : V u → Prop} {x : Key u} (hP : Proj P e g ν) (hB : BalancedOn H x) (E : Hyperedge u (r + 1) × F2 → Prop) :
    ((unif (Hyperedge u k × T × T')).pr fun ω => (projectSample e g H ω.2.2 ω.1 (P (fun l => x (ω.1 l)) ω.2.1)).1 = 1 ∧
        E (projectSample e g H ω.2.2 ω.1 (P (fun l => x (ω.1 l)) ω.2.1)).2) =
      ((unif (Hyperedge u k)).pr fun a => ∀ i, (∃ j, e j = i) ∨ H (a i)) *
        (law fun ω : Hyperedge u (r + 1) × N => (ω.1, par (r + 1) ν (fun l => x (ω.1 l)) ω.2)).pr E := by
  -- Draw each omitted position by s from a first position and a fresh bit. The tuple is still uniform.
  obtain ⟨s, hs, h1, h2⟩ := exists_position_with_key_bit hB
  have L1 : (law fun (q : Hyperedge u k × V k) (i : Fin k) => s (q.1 i, q.2 i)) = unif (Hyperedge u k) :=
    law_pi_pair_unif (X := fun _ => s) fun _ => hs
  have L2 : (law fun (p : (Hyperedge u k × V k) × Hyperedge u k) (i : Fin k) =>
      if ∃ j, e j = i then p.2 i else s (p.1.1 i, p.1.2 i)) = unif (Hyperedge u k) :=
    (law_comp_fst (e := fun (_ : Hyperedge u k) (q : Hyperedge u k × V k) (i : Fin k) => s (q.1 i, q.2 i)) (fun _ => L1)
      fun (p : Hyperedge u k × Hyperedge u k) (i : Fin k) => if ∃ j, e j = i then p.2 i else p.1 i).trans
      (law_piecewise (K := fun _ : Fin k => V u) fun i => ∃ j, e j = i)
  -- Given the tuple, the probability is f: that of E, if the tuple is accepted.
  let Ψ : Hyperedge u (r + 1) → V k → ℝ := fun b z => (unif (T × T')).pr fun t => E (b, g (P z t.1) t.2)
  let f : Hyperedge u k → ℝ := fun a =>
    Ψ (fun j => a (e j)) (fun l => x (a l)) * if ∀ i, (∃ j, e j = i) ∨ H (a i) then 1 else 0
  have a1 : ((unif (Hyperedge u k × T × T')).pr fun ω =>
      (projectSample e g H ω.2.2 ω.1 (P (fun l => x (ω.1 l)) ω.2.1)).1 = 1 ∧
      E (projectSample e g H ω.2.2 ω.1 (P (fun l => x (ω.1 l)) ω.2.1)).2) = (unif (Hyperedge u k)).ex f := by
    rw [pr_unif_prod]
    refine congrArg _ (funext fun a => ?_)
    simp only [projectSample_accepts_iff]
    refine (pr_const_and_eq_mul _ _ _).trans ?_
    show Ψ (fun j => a (e j)) (fun l => x (a l)) * _ = Ψ (fun j => a (e j)) (fun l => x (a l)) * _
    by_cases c : ∀ i, (∃ j, e j = i) ∨ H (a i)
    · rw [ite_eq_left c, ite_eq_left c]
    · rw [ite_eq_right c, ite_eq_right c]
  -- Acceptance depends only on the first positions a', and then the omitted key bits are the fresh bits w.
  have a2 (a' : Hyperedge u k) (w : V k) (a : Hyperedge u k) :
      (f fun i => if ∃ j, e j = i then a i else s (a' i, w i)) =
      (if ∀ i, (∃ j, e j = i) ∨ H (a' i) then 1 else 0) *
        Ψ (fun j => a (e j)) fun i => if ∃ j, e j = i then x (a i) else w i := by
    have m : (∀ i, (∃ j, e j = i) ∨ H (if ∃ j, e j = i then a i else s (a' i, w i))) ↔ ∀ i, (∃ j, e j = i) ∨ H (a' i) :=
      forall_congr' fun i => by
        by_cases c : ∃ j, e j = i
        · exact ⟨fun _ => .inl c, fun _ => .inl c⟩
        · rw [ite_eq_right c, h1]
    show Ψ (fun j => if ∃ j', e j' = e j then a (e j) else s (a' (e j), w (e j)))
      (fun l => x (if ∃ j, e j = l then a l else s (a' l, w l))) *
      (if ∀ i, (∃ j, e j = i) ∨ H (if ∃ j, e j = i then a i else s (a' i, w i)) then 1 else 0) = _
    by_cases c : ∀ i, (∃ j, e j = i) ∨ H (a' i)
    · rw [ite_eq_left c, ite_eq_left (m.2 c), mul_one, one_mul]
      refine congr (congrArg Ψ (funext fun j => ite_eq_left ⟨j, rfl⟩)) (funext fun i => ?_)
      by_cases d : ∃ j, e j = i
      · rw [ite_eq_left d, ite_eq_left d]
      · rw [ite_eq_right d, ite_eq_right d]; exact h2 (a' i, w i) ((c i).resolve_left d)
    · rw [ite_eq_right c, ite_eq_right fun z => c (m.1 z), mul_zero, zero_mul]
  -- Averaging over w gives the noisy parity, since P projects to it.
  have a3 (a : Hyperedge u k) :
      ((unif (V k)).ex fun w => Ψ (fun j => a (e j)) fun i => if ∃ j, e j = i then x (a i) else w i) =
      (unif N).pr fun n => E (fun j => a (e j), par (r + 1) ν (fun j => x (a (e j))) n) := by
    have l : (law fun w : V k × T × T' => g (P (fun i => if ∃ j, e j = i then x (a i) else w.1 i) w.2.1) w.2.2) =
        law fun n => par (r + 1) ν (fun j => x (a (e j))) n := pj_bit (hP fun i => x (a i))
    have l2 := congrArg (fun μ : Law F2 => μ.pr fun y => E (fun j => a (e j), y)) l
    simp only [pr_law] at l2
    rw [pr_unif_prod] at l2
    exact l2
  -- The positions at e are uniform.
  have a4 : ((unif (Hyperedge u k)).ex fun a => (unif N).pr fun n =>
        E (fun j => a (e j), par (r + 1) ν (fun j => x (a (e j))) n)) =
      (law fun ω : Hyperedge u (r + 1) × N => (ω.1, par (r + 1) ν (fun l => x (ω.1 l)) ω.2)).pr E := by
    rw [pr_law, pr_unif_prod, ← law_restrict (Ω := V u) e.injective]
    rfl
  -- So the probability is that of acceptance, times that of E for a noisy parity.
  have a5 : (unif (Hyperedge u k)).ex f = (unif ((Hyperedge u k × V k) × Hyperedge u k)).ex fun p =>
      f fun i => if ∃ j, e j = i then p.2 i else s (p.1.1 i, p.1.2 i) :=
    (congrArg (fun μ : Law (Hyperedge u k) => μ.ex f) L2).symm
  rw [a1, a5, ex_unif_pair, ex_unif_pair]
  simp only [a2, Law.ex_const_mul]
  rw [Law.ex_comm (unif (V k)), funext a3, a4, Law.pr_eq (unif (Hyperedge u k)), mul_comm, ← Law.ex_const_mul]
  exact congrArg _ (funext fun a => mul_comm _ _)

/-- One trial costs a table lookup for each position. -/
theorem hasCirc_projectSample {α : Type} [Bits α] (e : Fin (r + 1) ↪ Fin k) (g : F2 → T' → F2) (H : V u → Prop) (t : T')
    {a : α → Hyperedge u k} {y : α → F2} (ha : IsProj a) (hy : IsProj y) :
    HasCirc (fun w => projectSample e g H t (a w) (y w)) (k * (2 ^ u * (u + 2) + 1) + 1) := by
  have tb (i : Fin k) : HasCirc (fun w => if (∃ j, e j = i) ∨ H (a w i) then (1 : F2) else 0) (2 ^ u * (u + 2)) :=
    HasCirc.comp_proj (f := fun w => a w i)
      ((HasCirc.table fun v : V u => if (∃ j, e j = i) ∨ H v then (1 : F2) else 0).mono (by simp)) (by fun_prop)
  have pr := HasCirc.prod univ fun i _ => tb i
  rw [card_univ, Fintype.card_fin] at pr
  have c := pr.prodMk ((IsProj.hasCirc (s := 0) (f := fun w (j : Fin (r + 1)) => a w (e j)) (by fun_prop)).prodMk
    (IsProj.op (fun b _ => g b t) hy hy))
  refine HasCirc.congr (c.mono (by omega)) fun w => ?_
  refine Prod.ext (F2.prod_eq_ite univ (fun i => if (∃ j, e j = i) ∨ H (a w i) then (1 : F2) else 0)
    (c := ∀ i, (∃ j, e j = i) ∨ H (a w i)) ?_) rfl
  refine forall_congr' fun i => ?_
  by_cases c : (∃ j, e j = i) ∨ H (a w i)
  · rw [ite_eq_left c]; exact ⟨fun _ _ => rfl, fun _ => c⟩
  · rw [ite_eq_right c]; exact ⟨fun z => absurd z c, fun z => absurd (z (mem_univ i)) (by decide)⟩

end NoisyPredicate
