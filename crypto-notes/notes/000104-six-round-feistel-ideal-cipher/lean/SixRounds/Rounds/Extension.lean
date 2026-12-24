import SixRounds.Rounds.Ciphers
import Shared.Cryptography.Ideal.Simulation
import Shared.Probability.Part

/-!
# Following a construction by further rounds

This is the proof of Proposition 9.9, for any construction. Once the primitives of the further rounds are fixed, they amount
to a known permutation `ψ k` after the cipher. An ideal cipher followed by `ψ` is again an ideal cipher, and a distinguisher
for the long construction becomes one for the short construction that applies `ψ` itself. Averaging over the further
primitives gives the result.
-/

noncomputable section
namespace SixRounds
open Cryptography

variable {Q Q' R K X Ω α : Type}

/-! ## A cipher followed by known permutations -/

section
variable (ψ : K → Equiv.Perm X)

/-- The query to a cipher that is needed to answer the query `z` to that cipher followed by `ψ`. -/
def innerQuery (z : K × Bool × X) : K × Bool × X := (z.1, z.2.1, if z.2.1 then z.2.2 else (ψ z.1).symm z.2.2)

/-- The answer to `z`, given the answer `y` to the inner query. -/
def outerAnswer (z : K × Bool × X) (y : X) : X := if z.2.1 then ψ z.1 y else y

/-- The cipher `f` followed by `ψ`. -/
def followedBy (f : K × Bool × X → X) (z : K × Bool × X) : X := outerAnswer ψ z (f (innerQuery ψ z))

@[simp] theorem innerQuery_inv (z : K × Bool × X) : innerQuery ψ (innerQuery ψ⁻¹ z) = z := by
  obtain ⟨k, _ | _, x⟩ := z <;> simp [innerQuery, Equiv.Perm.inv_def]

theorem followedBy_inv (f : K × Bool × X → X) (z : K × Bool × X) :
    outerAnswer ψ z (followedBy ψ⁻¹ f (innerQuery ψ z)) = f z := by
  obtain ⟨k, _ | _, x⟩ := z <;> simp [followedBy, innerQuery, outerAnswer, Equiv.Perm.inv_def]

theorem followedBy_oracleOf (E : K → Equiv.Perm X) : followedBy ψ (oracleOf E) = oracleOf fun k => (E k).trans (ψ k) := by
  funext ⟨k, b, x⟩
  cases b <;> rfl

/-- An ideal cipher followed by known permutations is an ideal cipher. -/
theorem idealCipher_followedBy [Finite K] [Finite X] : (idealCipher K X).map (followedBy ψ) = idealCipher K X :=
  (law_congr (followedBy_oracleOf ψ)).trans (law_comp (law_mul_left ψ) oracleOf)

end

/-! ## The distinguisher for the short construction -/

/-- The primitives `p` of the short construction together with the further primitives `new`. The map `old` picks out the queries
that go to `p`. -/
def together {R : Type} (old : Q' → Option Q) (new : Q' → R) (p : Q → R) (z : Q') : R := (old z).elim (new z) p

/-- Run a distinguisher for the long construction, and supply the further rounds. -/
def shorten (old : Q' → Option Q) (new : Q' → R) (ψ : K → Equiv.Perm X) :
    QueryAlg (K × Bool × X ⊕ Q') (X ⊕ R) α → QueryAlg (K × Bool × X ⊕ Q) (X ⊕ R) α
  | .ret a => .ret a
  | .ask (.inl z) k => .ask (.inl (innerQuery ψ z)) fun a => shorten old new ψ (k (a.map (outerAnswer ψ z) id))
  | .ask (.inr z) k =>
    (old z).elim (shorten old new ψ (k (.inr (new z)))) fun z => .ask (.inr z) fun a => shorten old new ψ (k a)

section
variable (old : Q' → Option Q) (new : Q' → R) (ψ : K → Equiv.Perm X) {D : QueryAlg (K × Bool × X ⊕ Q') (X ⊕ R) α}

theorem shorten_atMost {q : ℕ} (h : D.AtMost q) : (shorten old new ψ D).AtMost q := by
  induction D generalizing q with
  | ret a => trivial
  | ask z k ih =>
    obtain _ | q := q
    · exact h.elim
    obtain z | z := z
    · exact fun a => ih _ (h _)
    · rw [shorten]
      cases old z
      · exact (ih _ (h _)).mono q.le_succ
      · exact fun a => ih _ (h _)

/-- In the real world the two distinguishers have the same output. -/
theorem run_shorten (f : K × Bool × X → X) (p : Q → R) :
    (shorten old new ψ D).run (Sum.map f p) = D.run (Sum.map (followedBy ψ f) (together old new p)) := by
  induction D with
  | ret a => rfl
  | ask z k ih =>
    obtain z | z := z
    · exact ih _
    · cases h : old z <;> simp [shorten, together, h, ih]

end

/-- The averaging argument. The further rounds are given by `ω`, drawn from `ν`. Suppose that the simulator `S'` draws `ω` and
then behaves like `S` with the further rounds undone. Then its advantage is at most that of `S`. -/
theorem advantage_extension [Finite K] [Finite X] {S : Simulator Q R (K × Bool × X) X} {S' : Simulator Q' R (K × Bool × X) X}
    {C : (Q → R) → K × Bool × X → X} {C' : (Q' → R) → K × Bool × X → X} {μ : Law (Q → R)} {μ' : Law (Q' → R)}
    {D : QueryAlg (K × Bool × X ⊕ Q') (X ⊕ R) Bool} {ε : ℝ} (ν : Law Ω) (old : Q' → Option Q) (new : Ω → Q' → R)
    (ψ : Ω → K → Equiv.Perm X)
    (split : ∀ ω, ∀ p ∈ μ.support, C' (together old (new ω) p) = followedBy (ψ ω) (C p))
    (real : (μ'.pr fun p => D.run (Sum.map (C' p) p) = true) =
      (ν.bind fun ω => μ.map (together old (new ω))).pr fun p => D.run (Sum.map (C' p) p) = true)
    (ideal : ∀ f, (S'.init.pr fun s => S'.run f D s = true) =
      ν.ex fun ω => S.init.pr fun s => S.run (followedBy (ψ ω)⁻¹ f) (shorten old (new ω) (ψ ω) D) s = true)
    (small : ∀ ω, S.advantage C μ (idealCipher K X) (shorten old (new ω) (ψ ω) D) ≤ ε) :
    S'.advantage C' μ' (idealCipher K X) D ≤ ε := by
  rw [Simulator.advantage, real, Law.pr_bind, Law.ex_congr _ ideal, Law.ex_comm (idealCipher K X)]
  refine ν.abs_ex_sub_le_const fun ω => le_of_eq_of_le ?_ (small ω)
  rw [Simulator.advantage]
  congr 2
  · exact μ.pr_congr_support fun p hp => by simp only [run_shorten, split ω p hp]
  · conv_rhs => rw [← idealCipher_followedBy (ψ ω)⁻¹]
    rfl

/-! ## The simulator that draws the further primitives in advance -/

section
variable (S : Simulator Q R (K × Bool × X) X) (ν : Law Ω) (old : Q' → Option Q) (new : Ω → Q' → R)
  (ψ : Ω → K → Equiv.Perm X)

/-- Draw the further rounds, and run `S` on the cipher with these rounds undone. -/
@[reducible] def extended : Simulator Q' R (K × Bool × X) X where
  State := Ω × S.State
  init := ν.prod S.init
  step s z := (old z).elim (.ret (new s.1 z, s)) fun z =>
    ((S.step s.2 z).subst fun x => (QueryAlg.query (innerQuery (ψ s.1)⁻¹ x)).map (outerAnswer (ψ s.1)⁻¹ x)).map
      fun p => (p.1, s.1, p.2)

/-- In the ideal world they have the same output too, and the two simulators make equally many queries. -/
theorem extended_run (f : K × Bool × X → X) (D : QueryAlg (K × Bool × X ⊕ Q') (X ⊕ R) α) (ω : Ω) (s : S.State) :
    (extended S ν old new ψ).run f D (ω, s) = S.run (followedBy (ψ ω)⁻¹ f) (shorten old (new ω) (ψ ω) D) s ∧
    (extended S ν old new ψ).queries f D (ω, s) =
      S.queries (followedBy (ψ ω)⁻¹ f) (shorten old (new ω) (ψ ω) D) s := by
  induction D generalizing s with
  | ret a => exact ⟨rfl, rfl⟩
  | ask z k ih =>
    obtain z | z := z
    · simp [shorten, Simulator.run, Simulator.queries, ih, followedBy_inv]
    · have : (fun x => outerAnswer (ψ ω)⁻¹ x (f (innerQuery (ψ ω)⁻¹ x))) = followedBy (ψ ω)⁻¹ f := rfl
      cases h : old z <;> simp [shorten, Simulator.run, Simulator.queries, ih, h, this, QueryAlg.asked_subst]

end

/-- **Further rounds preserve indifferentiability.** -/
theorem indifferentiable_extension [Finite K] [Finite X] {C : (Q → R) → K × Bool × X → X}
    {C' : (Q' → R) → K × Bool × X → X} {μ : Law (Q → R)} {μ' : Law (Q' → R)} {q qS : ℕ} {ε : ℝ}
    (h : Indifferentiable C μ (idealCipher K X) q qS ε) (ν : Law Ω) (old : Q' → Option Q) (new : Ω → Q' → R)
    (ψ : Ω → K → Equiv.Perm X) (split : ∀ ω, ∀ p ∈ μ.support, C' (together old (new ω) p) = followedBy (ψ ω) (C p))
    (real : (ν.bind fun ω => μ.map (together old (new ω))) = μ') : Indifferentiable C' μ' (idealCipher K X) q qS ε := by
  obtain ⟨S, h⟩ := h
  refine ⟨extended S ν old new ψ, fun D hD => ⟨fun f hf s hs => ?_, ?_⟩⟩
  · obtain ⟨ω, -, hs⟩ := Law.mem_support_bind.1 hs
    obtain ⟨s, mem, rfl⟩ := Law.mem_support_map.1 hs
    rw [(extended_run S ν old new ψ f D ω s).2]
    refine (h _ (shorten_atMost _ _ _ hD)).1 _ ?_ s mem
    rw [← idealCipher_followedBy (ψ ω)⁻¹]
    exact Law.mem_support_map.2 ⟨f, hf, rfl⟩
  · refine advantage_extension ν old new ψ split (by rw [real]) (fun f => ?_) fun ω => (h _ (shorten_atMost _ _ _ hD)).2
    exact ν.ex_congr fun ω => S.init.pr_congr fun s => by rw [← (extended_run S ν old new ψ f D ω s).1]

/-- Uniform old primitives together with uniform further ones are uniform. -/
theorem unif_together [Finite Q] [Finite Q'] [Finite R] [Nonempty R] {old : Q' → Option Q} (ι : Q → Q')
    (h : Function.IsPartialInv ι old) :
    ((unif (Q' → R)).bind fun new => (unif (Q → R)).map (together old new)) = unif (Q' → R) := by
  have extend (new : Q' → R) (p : Q → R) : together old new p = Function.extend ι p new := funext fun z' => by
    cases hz : old z' with
    | none => rw [together, hz, Function.extend_apply' _ _ _ (by simp [← h _ _, hz]), Option.elim_none]
    | some z => rw [together, hz, ← (h z z').1 hz, h.injective.extend_apply, Option.elim_some]
  exact (law_prod fun p : (Q' → R) × (Q → R) => together old p.1 p.2).symm.trans
    ((law_congr fun p : (Q' → R) × (Q → R) => extend p.1 p.2).trans (law_extend h.injective))

end SixRounds
