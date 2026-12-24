import OneKey.Cipher
import OneKey.Events.Coincidence

/-!
# Giving away the whole codebook

In both worlds the cipher is a uniform permutation `F`. Once the distinguisher has all of it, `F` is just part of a link of
the cycle. What remains is a cycle with one round fewer, in which `Pᵣ⁻¹` plays the part of the cipher.
-/

namespace OneKey
open Cryptography Equiv Finset

variable {K X : Type} {r qe qp : ℕ}

/-- The links of the shorter cycle. The first is `φ₀ ∘ F⁻¹ ∘ φᵣ`, and the others are as before. -/
def absorb (F : Perm X) (φ : Fin (r + 1 + 1) → Perm X) : Fin (r + 1) → Perm X :=
  fun i => if i.val = 0 then φ i.castSucc * (F⁻¹ * φ (Fin.last _)) else φ i.castSucc

private theorem sequential_absorb (F : Perm X) (φ : Fin (r + 1 + 1) → Perm X) (P : Fin r → Perm X) :
    sequential (absorb F φ) P = sequential (Fin.init φ) P * (F⁻¹ * φ (Fin.last _)) := by
  suffices ∀ (g : Perm X) (r) (φ : Fin (r + 1) → Perm X) (P),
      sequential (fun i => if i.val = 0 then φ i * g else φ i) P = sequential φ P * g from this _ r (Fin.init φ) P
  intro g r φ P
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [sequential, sequential, mul_assoc _ _ g, ← ih]
    rfl

/-- The distinguisher for the shorter cycle. It answers queries to the cipher itself, from `F`. -/
private def shorten (F : Perm X) : QueryAlg (Query (Fin (r + 1)) X) X Bool → QueryAlg (Query (Fin r) X) X Bool
  | .ret b => .ret b
  | .ask (none, q) next => shorten F (next (bothWays F q))
  | .ask (some i, d, x) next =>
    .ask (Fin.lastCases (none, !d, x) (fun j => (some j, d, x)) i) fun y => shorten F (next y)

private theorem run_shorten (F E : Perm X) (P : Fin r → Perm X) (D : QueryAlg (Query (Fin (r + 1)) X) X Bool) :
    (shorten F D).run (oracle E P) = D.run (oracle F (Fin.snoc P E⁻¹)) := by
  induction D with
  | ret => rfl
  | ask q next ih =>
    obtain ⟨_ | i, d, x⟩ := q
    · exact ih _
    · simp only [shorten, QueryAlg.run, ih]
      congr 2
      induction i using Fin.lastCases <;> cases d <;> simp [oracle, bothWays, Perm.inv_def]

private theorem costs_shorten (F : Perm X) (a : Option (Fin r)) {D : QueryAlg (Query (Fin (r + 1)) X) X Bool} {m : ℕ}
    (h : D.CostsAtMost (fun q => if q.1 = some (a.elim (Fin.last r) Fin.castSucc) then 1 else 0) m) :
    (shorten F D).CostsAtMost (fun q => if q.1 = a then 1 else 0) m := by
  induction D generalizing m with
  | ret => trivial
  | ask q next ih =>
    obtain ⟨_ | i, d, x⟩ := q
    · exact ih _ (by simpa using h.2 _)
    · have same : (Fin.lastCases (none, !d, x) (fun j => (some j, d, x)) i : Query (Fin r) X).1 = a ↔
          some i = some (a.elim (Fin.last r) Fin.castSucc) := by
        induction i using Fin.lastCases <;> cases a <;> simp [(Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
      simp only [shorten, QueryAlg.CostsAtMost, same]
      exact ⟨h.1, fun y => ih y (h.2 y)⟩

variable [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- Any number of queries to the cipher costs one round. -/
theorem Adv_le_codebook (key : Law K) (φ : K → Fin (r + 1 + 1) → Perm X) :
    Adv key (fun k => sequential (φ k)) qe qp ≤
      (unif (Perm X)).ex fun F => Adv key (fun k => sequential (absorb F (φ k))) qp qp := by
  refine Adv_le_iff.2 fun D hD => le_trans (le_of_eq ?_) (Law.abs_ex_sub_le _ fun F =>
    advantage_le_Adv (D := shorten F D) ⟨costs_shorten F none (hD.2 _), fun j => costs_shorten F (some j) (hD.2 _)⟩)
  have last (f : (Fin (r + 1) → Perm X) → ℝ) : (unif (Fin (r + 1) → Perm X)).ex f =
      (unif (Fin r → Perm X)).ex fun P => (unif (Perm X)).ex fun L => f (Fin.snoc P L) := by
    rw [unif_pi, Law.pi_finSnoc, unif_pi]
    rfl
  simp only [QueryAlg.advantage, Law.pr_eq, realWorld, idealWorld, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_pure,
    run_shorten, last]
  refine congrArg abs (congrArg₂ _ ?_ (Law.ex_congr _ fun F => ?_))
  · rw [Law.ex_comm (unif (Perm X)) key]
    refine Law.ex_congr _ fun k => ?_
    rw [Law.ex_comm (unif (Perm X))]
    refine Law.ex_congr _ fun P => ?_
    -- The last permutation and the cipher determine each other.
    rw [← ex_unif_equiv ((Equiv.mulLeft (φ k (Fin.last _))⁻¹).trans (Equiv.mulRight (sequential (Fin.init (φ k)) P)⁻¹))]
    refine Law.ex_congr _ fun F => ?_
    simp [sequential, sequential_absorb, mul_assoc]
  · rw [Law.ex_comm, ← ex_unif_comp (law_inv (Ω := Perm X))]

/-- For almost every codebook, the new link too is made by few keys. -/
theorem pr_absorb_crowded [Fintype K] {μ n : ℕ} (hK : Fintype.card K ≤ Fintype.card X) (hμ : 1 ≤ μ) (hn : 1 ≤ n)
    {φ : K → Fin (r + 1 + 1) → Perm X} (hφ : ∀ i, Multiplicity (φ · i) μ) :
    ((unif (Perm X)).pr fun F => ¬∀ i, Multiplicity (fun k => absorb F (φ k) i) (μ * n)) ≤
      Fintype.card (X × X) / n.factorial := by
  rw [← pr_unif_comp (law_inv (Ω := Perm X)), ← mul_one_div]
  refine le_trans (Law.pr_mono _ fun F crowded => ?_) (Law.pr_exists_le_card_mul_const _ fun e : X × X =>
    pr_many_coincidences hK hμ n (fun k => φ k (Fin.last _) e.1) (fun k => (φ k 0).symm e.2) (hφ _ _))
  contrapose! crowded
  intro i v u
  by_cases first : i.val = 0
  · obtain rfl : i = 0 := Fin.ext first
    simpa [absorb, eq_symm_apply] using (crowded (v, u)).le
  · simpa only [absorb, ite_eq_right first] using (hφ i.castSucc v u).trans (Nat.le_mul_of_pos_right μ hn)

end OneKey
