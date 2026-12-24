import ShannonKEM.Quantum.Simulation.Gadgets
import ShannonKEM.Quantum.Simulation.Phases
/-!
# A layer of queries, from a gadget for their signs

Between two layers of Hadamard gates, a gadget for the sign `(-1)^⟨y, H x⟩` answers the query
`|x, y⟩ ↦ |x, y + H x⟩` exactly.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Shared.Quantum
variable {W Q κ In Out : Type} [DecidableEq Q] {g d : ℝ}

/-- Hadamard gates on other qubits leave the ancillas in the state |0⟩. -/
theorem hadamards_clean {q : κ → Q} {a : Q} (other : ∀ k, a ≠ q k) (l : List κ) {ψ : Ket (Bits Q)}
    (clean : ∀ z, z a ≠ 0 → ψ z = 0) :
    ∀ z, z a ≠ 0 → l.foldl (fun ψ k => hadamard (q k) ψ) ψ z = 0 := by
  induction l generalizing ψ with
  | nil => exact clean
  | cons k l ih =>
    refine ih fun z hz => ?_
    have zero (b : Bit) := clean (update z (q k) b) (by rwa [update_of_ne (other k)])
    simp [hadamard, zero]

/-- **Answering `n` queries at once**, each with a copy of the gadget and ancillas of its own. -/
theorem Gadget.answers_queries [Fintype Out] {φ : RandomFunction → Bits W → Bits (In ⊕ Out) → Bit}
    (gadget : Signs g d φ) : ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A),
    ∀ (Q W' : Type) [Fintype Q] [DecidableEq Q] (w : W → W') (width n : ℕ), n ≤ width →
    ∀ registers : Fin n × (In ⊕ Out) ↪ Q,
    ∃ U, Performable (n * (g + 2 * Fintype.card Out)) (d + 2) (n * (2 ^ 14 * g)) U ∧
      ∀ R (c : Bits W') (H : Bits In → Bits Out), (∀ x y, φ R (c ∘ w) (x ⧺ y) = ∑ o, y o * H x o) →
      ∀ ψ, U R c (beside (Embedding.inl : Q ↪ Q ⊕ Fin width × A) (blank Embedding.inl) ψ) =
        beside Embedding.inl (blank (Embedding.inl : Q ↪ _)) (applyQueries H registers ψ) := by
  obtain ⟨A, _, a, _, costs, spec⟩ := gadget
  refine ⟨A, ‹_›, inferInstance, fun Q W' _ _ w width n room registers => ?_⟩
  let E : Fin n × ((In ⊕ Out) ⊕ A) ↪ Q ⊕ Fin width × A :=
    ⟨fun p => p.2.map (fun r => registers (p.1, r)) (Prod.mk (Fin.castLE room p.1)), by
      rintro ⟨i, p | p⟩ ⟨j, q | q⟩ <;> simp [Fin.ext_iff]⟩
  let q (k : Fin n × Out) : Q ⊕ Fin width × A := inl (registers (k.1, inr k.2))
  have distinct : Injective q := by rintro ⟨_, _⟩ ⟨_, _⟩; simp [q]
  have nodup := Finset.nodup_toList (Finset.univ : Finset (Fin n × Out))
  refine ⟨_, (((performable_hadamards distinct nodup).andThen
    (costs.spread E fun _ => w).performable).andThen
    (performable_hadamards distinct (List.nodup_reverse.2 nodup))).congr ?_ (by linarith)
    (fun _ _ _ => rfl) (by simp), fun R c H signs ψ => ?_⟩
  · simp only [List.length_reverse, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul]
    linarith
  rw [← applyQueries_beside (isOutside_blank _)]
  have clean (b) (z : Bits (Q ⊕ Fin width × A)) (hz : z (inr b) ≠ 0) :
      beside Embedding.inl (blank Embedding.inl) ψ z = 0 :=
    mul_eq_zero_of_right _ (ite_eq_right fun h => hz (h _ fun _ => inl_ne_inr))
  generalize beside Embedding.inl (blank Embedding.inl) ψ = Ψ at clean ⊢
  funext z
  have placed : Injective fun p => (inl (registers p) : Q ⊕ Fin width × A) :=
    inl_injective.comp registers.injective
  rw [List.foldl_reverse]
  refine Eq.trans (congrArg (fun Φ : Ket (Bits (Q ⊕ Fin width × A)) =>
      Finset.univ.toList.foldr (fun k => hadamard (q k)) Φ z) (funext fun z => ?_))
    ((hadamard_sandwich distinct (c := fun k z => H (fun i => z (inl (registers (k.1, inl i)))) k.2)
      (fun _ _ _ _ => by simp [q]) nodup (fun _ => 1) (fun _ _ _ _ => rfl) Ψ z
      (z + extend (fun p => inl (registers p))
        (fun p => ((0 : Bits In) ⧺ H fun i => z (inl (registers (p.1, inl i)))) p.2) 0)
      (fun k _ => ?_) fun b hb => ?_).trans (one_mul _))
  · -- The ancillas are clean, so the gadget applies the right sign.
    by_cases nonzero : ∃ b, z (inr b) ≠ 0
    · obtain ⟨b, hb⟩ := nonzero
      simp only [hadamards_clean (q := q) (fun _ => inr_ne_inl) _ (clean b) z hb, mul_zero]
    rw [one_mul, Finset.sum_map_toList, Fintype.sum_prod_type, Action.spread_phase]
    refine congrArg (sgn · * _) (Finset.sum_congr rfl fun i _ => ?_)
    refine Eq.trans (congrArg (a.phase R (c ∘ w)) (funext ?_)) ((spec R (c ∘ w) _).2.2.trans
      (signs (fun p => z (inl (registers (i, inl p)))) fun o => z (q (i, o))))
    rintro ((_ | _) | b)
    exacts [rfl, rfl, not_not.1 fun h => nonzero ⟨_, h⟩]
  · rw [Pi.add_apply, placed.extend_apply _ _ (k.1, inr k.2)]
    rfl
  · refine (congrArg (z b + ·) ?_).trans (add_zero _)
    by_cases used : ∃ p, inl (registers p) = b
    · obtain ⟨⟨i, p | p⟩, rfl⟩ := used
      · rw [placed.extend_apply _ _ (i, inl p)]
        rfl
      · exact absurd rfl (hb (i, p) (by simp))
    · rw [extend_apply' (f := fun p => inl (registers p)) _ _ _ used]
      rfl

end ShannonKEM.KEM.Simulation
