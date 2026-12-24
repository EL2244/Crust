import Shared.Cryptography.Ideal.Transcripts
import Shared.Cryptography.Pseudorandom.LazyCircuits

/-!
# Levin's trick

A table that is read at a secret hash of the input looks like a random function until two queries have the same hash. So a
pseudorandom table gives a pseudorandom function, against attackers that are small compared with the table.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography

variable {X I Y : Type} [Finite X] [Fintype I] [Finite Y] [Nonempty Y]

/-- If the queries in `τ` have different hashes, then a random table gives the answers in `τ` as often as a random
function does. -/
theorem pr_agrees_hashed {τ : List (X × Y)} {h : X → I} (distinct : ∀ p ∈ τ, ∀ p' ∈ τ, h p.1 = h p'.1 → p.1 = p'.1) :
    ((unif (I → Y)).pr fun G => Agrees (fun x => G (h x)) τ) = (unif (X → Y)).pr (Agrees · τ) := by
  let Asked := {x // ∃ p ∈ τ, p.1 = x}
  let E (g : Asked → Y) : Prop := ∀ p (hp : p ∈ τ), g ⟨p.1, p, hp, rfl⟩ = p.2
  have inj : Function.Injective fun x : Asked => h x.1 := by
    rintro ⟨_, p, hp, rfl⟩ ⟨_, p', hp', rfl⟩ same
    exact Subtype.ext (distinct p hp p' hp' same)
  exact (pr_unif_comp (law_restrict inj) E).trans (pr_unif_comp (law_restrict Subtype.val_injective) E).symm

/-- A uniform table that is read at a universal hash looks like a uniform function, up to the chance of a collision. -/
theorem queryIndist_hashed {H : Law (X → I)} (universal : H.IsUniversalHash) (q : ℕ) :
    QueryIndist q (q ^ 2 / Fintype.card I) (H.bind fun h => law fun (G : I → Y) x => G (h x)) (unif (X → Y)) := by
  classical
  refine .of_agrees (by positivity) fun τ short _ _ _ => ?_
  let collide (h : X → I) : Prop := ∃ p ∈ τ.toFinset, ∃ p' ∈ τ.toFinset, h p.1 = h p'.1 ∧ p.1 ≠ p'.1
  have pair (x x' : X) : (H.pr fun h => h x = h x' ∧ x ≠ x') ≤ 1 / Fintype.card I := by
    by_cases same : x = x'
    · exact (H.pr_eq_zero fun _ h => h.2 same).le.trans (by positivity)
    · simpa [same] using universal x x' same
  have rare : H.pr collide ≤ q ^ 2 / Fintype.card I := by
    have few : (τ.toFinset.card : ℝ) * τ.toFinset.card ≤ q * q := by
      have := τ.toFinset_card_le.trans short
      exact_mod_cast Nat.mul_le_mul this this
    refine (H.pr_exists_mem_le_card_mul _ fun p _ => H.pr_exists_mem_le_card_mul _ fun p' _ => pair p.1 p'.1).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right few (by positivity)).trans_eq (by ring)
  calc (1 - q ^ 2 / Fintype.card I) * (unif (X → Y)).pr (Agrees · τ)
      ≤ (1 - H.pr collide) * (unif (X → Y)).pr (Agrees · τ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Law.pr_nonneg _ _)
    _ = H.ex fun h => if collide h then 0 else (unif (X → Y)).pr (Agrees · τ) := by rw [Law.ex_ite]; ring
    _ ≤ H.ex fun h => (unif (I → Y)).pr fun G => Agrees (fun x => G (h x)) τ := H.ex_mono fun h => by
        split_ifs with bad
        · exact Law.pr_nonneg _ _
        · exact (pr_agrees_hashed fun p hp p' hp' same => not_not.1 fun ne =>
            bad ⟨p, List.mem_toFinset.2 hp, p', List.mem_toFinset.2 hp', same, ne⟩).ge

/-- **Levin's trick.** A pseudorandom table that is read at a universal hash is a pseudorandom function. The reduction is
given the whole table, and answers each query by looking it up. -/
theorem prf_of_table {A K : Type} [Finite A] [Nonempty A] [Finite K] [Nonempty K] [Bits X] [Faithful X] [Nonempty X]
    [Bits I] [Faithful I] {hash : A → X → I} {table : K → I → F2} {S T c : ℕ} {ε : ℝ}
    (random : Pseudorandom (law table) T ε) (universal : (law hash).IsUniversalHash) (circ : ∀ a, HasCirc (hash a) c)
    (size : S * (c + Fintype.card I * (len I + 2) + 1) ≤ T) :
    PRF (fun (key : A × K) x => table key.2 (hash key.1 x)) S (ε + S ^ 2 / Fintype.card I) := by
  refine OracleIndist.trans ?_ (queryIndist_hashed universal S).oracleIndist
  rw [law_prod, law_bind]
  refine .bind _ fun a => Indist.oracleIndist random (O := fun G x => G (hash a x)) ?_ size
  exact (HasCirc.lookup (IsProj.id.fst.hasCirc (s := 0)) ((circ a).comp_proj IsProj.id.snd)).mono (by simp)

end WeightedVote
