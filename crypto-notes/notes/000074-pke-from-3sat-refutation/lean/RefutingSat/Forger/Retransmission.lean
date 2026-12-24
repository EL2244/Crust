import Shared.Cryptography.Indist

/-!
# Sending bits again until they are seen (Lemma 8.4)

This is the argument of Section 2.2, for any kind of clause and key. All we use is that a forged list looks uniform, that
its key gives no star to any of its own clauses, and that the key gives a star to a fresh clause with probability `q`.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography

variable {C K ι : Type} [Bits C] [Finite C] [Nonempty C] [Fintype ι] {S : ℕ} {ε q : ℝ}

/-- One turn: publish a forged clause for 0, and a fresh clause for 1. -/
def turn (message : ι → F2) (clauses : (ι → C) × (ι → C)) (i : ι) : C :=
  if message i = 1 then clauses.2 i else clauses.1 i

theorem turn_looks_uniform {forged : Law (ι → C)} (looks : forged ≈[S, ε] unif _) (message : ι → F2) :
    (forged.prod (unif _)).map (turn message) ≈[S, ε] unif _ := by
  have uniform : ((unif (ι → C)).prod (unif _)).map (turn message) = unif _ := by
    rw [unif_fun]
    exact Law.pi_resample (fun _ : ι => unif C) (message · = 1)
  have := (looks.prod (Indist.refl (unif (ι → C)))).map_proj (f := turn message)
    (.pi fun i => .ite _ ((IsProj.apply i).comp IsProj.id.snd) ((IsProj.apply i).comp IsProj.id.fst))
  rwa [uniform, add_zero] at this

/-- After `J` turns the published clauses still look uniform. No 0 has a star, and a 1 has exactly one, unless it was
missed in every turn. -/
theorem retransmission (star : C → K → F2) {forged : Law (ι → C)} (key : (ι → C) → K) (looks : forged ≈[S, ε] unif _)
    (own : ∀ Φ i, star (Φ i) (key Φ) = 0) (fresh : q ≤ forged.ex fun Φ => (unif C).pr (star · (key Φ) = 1))
    (q_le : q ≤ 1) (J : ℕ) (message : ι → F2) :
    ∃ μ : Law ((Fin J → ι → C) × (Fin J → K)), μ.map Prod.fst ≈[S, J * ε] unif _ ∧
      ∀ i, (μ.pr fun c => ∑ t, star (c.1 t i) (c.2 t) ≠ message i) ≤ if message i = 1 then (1 - q) ^ J else 0 := by
  classical
  induction J generalizing message with
  | zero =>
    refine ⟨(unif _).map (·, Fin.elim0), (Indist.of_eq rfl).mono le_rfl (by simp), fun i => ?_⟩
    rcases F2.eq_zero_or_one (message i) with h | h <;> simp [h, Law.pr_true, Law.pr_false]
  | succ J ih =>
    choose later later_looks later_reads using ih
    let unread (ω : (ι → C) × (ι → C)) (i : ι) : F2 := message i + star (turn message ω i) (key ω.1)
    refine ⟨(forged.prod (unif _)).bind fun ω => (later (unread ω)).map fun c =>
      (Fin.cons (turn message ω) c.1, Fin.cons (key ω.1) c.2), ?_, fun i => ?_⟩
    · have both := (Indist.pair _ (turn_looks_uniform looks message) fun ω => later_looks (unread ω)).map_proj
        (IsProj.cons IsProj.id.fst IsProj.id.snd)
      rw [← law_id (Ω := Fin (J + 1) → ι → C), law_finCons]
      exact both.mono le_rfl (by push_cast; linarith)
    · have shift : ∀ a b m : F2, a + b ≠ m ↔ b ≠ m + a := by decide
      simp only [Law.pr_bind, Law.pr_map, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, shift]
      refine (Law.ex_mono _ fun ω => later_reads (unread ω) i).trans ?_
      rcases F2.eq_zero_or_one (message i) with h | h
      · simp [unread, turn, h, own]
      · have missed : ∀ a : F2, 1 + a = 1 ↔ ¬a = 1 := by decide
        rw [Law.ex_ite, ite_eq_left h, mul_zero, add_zero, pow_succ']
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
        simp only [unread, turn, h, ite_true, missed]
        rw [Law.pr_not, Law.pr_prod]
        refine sub_le_sub_left (fresh.trans_eq (forged.ex_congr fun Φ => ?_)) 1
        rw [unif_fun]
        exact (Law.pr_pi_apply (fun _ : ι => unif C) i _).symm

end RefutingSat
