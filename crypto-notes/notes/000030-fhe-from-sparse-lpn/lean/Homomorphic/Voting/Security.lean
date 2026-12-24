import Homomorphic.Voting.Scheme

/-!
# The scheme is secure (Proposition 9.5)

Each key protects only functions of earlier keys, so the tables of the gates can be replaced one at a time, from the last to the
first, by tables that have nothing to do with the keys of level 0. What remains is `R` independent copies of the bit, each under
a key that is used for nothing else. No circular assumption is needed.
-/

noncomputable section
namespace Homomorphic.Unreliable.Hides
open Complexity Cryptography

variable {K Copy Public Secret Tables : Type} [Finite K] [Zero K] [Finite Secret] [Nonempty Secret] [Bits Public] [Bits Copy]
  [Bits Tables] {U : Unreliable K Copy Public Secret Tables} {R w S : ℕ} {ε : ℝ}

/-- The tables of all levels together hide the keys of level 0. -/
theorem levels (hides : U.Hides S ε) (W : Gates (Ballot R) Unit w) (d : ℕ) : ∃ ν, ∀ first,
    (((((unif Secret).iid (Fin w)).iid (Fin R)).iid (Fin d)).bind fun σ =>
      Law.pi fun j : Fin d => U.levelTables W (U.levelKeys W first σ j j.2.le) (σ j)) ≈[S, d * (R * (w * ε))] ν := by
  obtain ⟨ν, gate⟩ := hides.tables
  refine ⟨_, fun first => indist_scan (X := fun _ => Fin R → K) _ (fun _ => U.nextKeys W) first (fun _ => U.levelTables W)
    (fun _ => (ν.iid (Fin w)).iid (Fin R)) fun _ keys => ?_⟩
  have := Indist.pi fun _ : Fin R => circuitTables_hide W (ballot keys keys fun _ _ => 0) gate
  rwa [Law.pi_bind, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this

/-- **Proposition 9.5.** -/
theorem leveled (hides : U.Hides S ε) (W : Gates (Ballot R) Unit w) (d : ℕ) :
    (U.leveled W d).Hides S ((2 * d * w + 1) * R * ε) := by
  obtain ⟨ν, levels⟩ := hides.levels W d
  let arrange (T : Fin d → Fin R → Fin w → Tables) (v : Fin R → Public × Copy) := ((fun r => (v r).1, T), ((0 : F2), fun r => (v r).2))
  let ideal (x : F2) := ν.bind fun T => ((U.view x).iid (Fin R)).map (arrange T)
  have near (x) : (U.leveled W d).view (fun _ => x) ≈[S, d * (R * (w * ε))] ideal x := by
    have := Indist.bind ((unif K).iid (Fin R)) fun first => Indist.bind (Law.pi fun r => U.publish (first r)) fun E =>
      Indist.bind (Law.pi fun r => U.encrypt (E r) x) fun c =>
        (levels first).map_proj (f := fun T => ((E, T), ((0 : F2), c))) (by fun_prop)
    convert this using 1 <;> ext φ
    · simp only [Encryption.view, Unreliable.leveled, Law.ex_bind, Law.ex_map]
      refine Law.ex_congr _ fun first => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun E => ?_)
      exact (Law.ex_congr _ fun σ => Law.ex_comm _ _ _).trans (Law.ex_comm _ _ _)
    · simp only [ideal, Law.ex_bind, Law.ex_map]
      rw [Law.ex_comm]
      simp only [view, Law.iid, Law.pi_bind, Law.pi_map, Law.ex_bind, Law.ex_map, arrange]
  intro x x'
  have copies : ideal x ≈[S, _] ideal x' :=
    Indist.bind ν fun T => ((hides.encrypt x x').iid (Fin R)).map_proj (f := arrange T) (by fun_prop)
  exact (((near x).trans copies).trans (near x').symm).mono le_rfl (le_of_eq (by rw [Fintype.card_fin]; ring))

end Homomorphic.Unreliable.Hides
