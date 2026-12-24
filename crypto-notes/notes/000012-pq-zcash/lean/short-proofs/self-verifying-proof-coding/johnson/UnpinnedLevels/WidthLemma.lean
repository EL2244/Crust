import UnpinnedLevels.AssumedCount
import Mathlib.FieldTheory.Finite.Extension
/-! The width lemma: the coding fact for one row over the finite extensions of the field gives it for all rows at once. -/
open Finset Polynomial Classical
set_option linter.deprecated false
namespace TowerProofs.HiddenFolds
def M1 (E : Type) [Field E] [Fintype E] (n k a B : ℕ) (pt : ℕ → E) : Prop := ∀ u v : Fin n → E, #{r : E | ∃ I : Finset (Fin n), a ≤ #I ∧ (∃ p : E[X], p.degree < k ∧ ∀ x ∈ I, p.eval (pt x) = u x + r * v x) ∧
  ¬ ∃ p q : E[X], p.degree < k ∧ q.degree < k ∧ ∀ x ∈ I, p.eval (pt x) = u x ∧ q.eval (pt x) = v x} ≤ B
variable {K : Type} [Field K] [Fintype K] {pt : ℕ → K} {n k a B : ℕ}
theorem MCA.one (h : MCA pt n k a B) : M1 K n k a B pt := fun u v => by simpa using h 1 (fun x _ => u x) fun x _ => v x
theorem width [CharP K 2] (k0 : 0 < k) (h : ∀ (E : Type) [Field E] [Fintype E] [Algebra K E], M1 E n k a B fun x => algebraMap K E (pt x)) : MCA pt n k a B := fun N u v => by
  let E := FiniteField.Extension K 2 (N + 1); have := Fintype.ofFinite E; let b := Module.finBasisOfFinrankEq K E (FiniteField.finrank_extension K 2 (N + 1))
  let pk := fun s : ℕ → K => ∑ j : Fin N, s j • b j.castSucc
  have d : ∀ r : E[X], r.degree < k → r.natDegree < k := fun r a => by by_cases z : r = 0; exacts [by simpa [z], (natDegree_lt_iff_degree_lt z).2 a]
  rw [← card_image_of_injective _ (algebraMap K E).injective]
  refine (card_le_card fun z y => ?_).trans (h E (fun x => pk (u x)) fun x => pk (v x))
  obtain ⟨z, y', rfl⟩ := mem_image.1 y; obtain ⟨I, l, x, y⟩ := (mem_filter.1 y').2; choose! p x w using x
  refine mem_filter.2 ⟨mem_univ _, I, l, ⟨∑ j : Fin N, b j.castSucc • (p j).map (algebraMap K E), (degree_sum_le ..).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun j _ => (degree_smul_le ..).trans_lt (degree_map_le.trans_lt (x j j.2))), fun j o => ?_⟩,
    fun ⟨r, s, c, e, t⟩ => y fun ρ o => ?_⟩
  · rw [eval_finset_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun ρ _ => ?_
    rw [eval_smul, eval_map_apply, w ρ ρ.2 j o, map_add, map_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def]; ring
  have hL : ∀ s, b.coord (Fin.castSucc ⟨ρ, o⟩) (pk s) = s ρ := fun s => by simp only [pk, map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply, Fin.castSucc_inj]; simp
  obtain ⟨r', r1, r2⟩ := proj (b.coord (Fin.castSucc ⟨ρ, o⟩)) r (d r c); obtain ⟨s', s1, s2⟩ := proj (b.coord (Fin.castSucc ⟨ρ, o⟩)) s (d s e)
  exact ⟨r', s', r1, s1, fun j o => ⟨(r2 _).trans ((congrArg _ (t j o).1).trans (hL _)), (s2 _).trans ((congrArg _ (t j o).2).trans (hL _))⟩⟩
end TowerProofs.HiddenFolds
namespace RecursiveVerifier
open TowerProofs TowerProofs.HiddenFolds TowerField
/-- the coding fact, one row, at the exponent-7 count -/
def Ln.MutualRow (n : Ln) : Prop := n.cntSeven → ∀ (E : Type) [Field E] [Fintype E] [Algebra FF E], HiddenFolds.M1 E (n.t * 2 ^ n.d) n.k n.a n.B fun x => algebraMap FF E (ptE x)
theorem Ln.MutualRow.all {n : Ln} (h : n.MutualRow) (k : 0 < n.k) : n.M := fun c => width k (h c)
/-- mca_of gives it where its count is no larger -/
theorem mutual_row_of {n : Ln} {e m B} (h : n.ok e) (l : n.B ≤ B) : Ln.MutualRow { n with cm := m, B := B } := fun _ E _ _ _ u v => have : CharP E 2 := charP_of_injective_algebraMap (algebraMap FF E).injective 2
  ((mca_of (pt := fun x => algebraMap FF E (ptE x)) _ _ _ (fun _ _ y => ptE_inj h.1.2.2.2.1 ((algebraMap FF E).injective y)) h.2.2.2).one u v).trans l
theorem chain_k : ∀ r n, chainU r n → ∀ x ∈ n :: r, 0 < x.k
  | [], _, h => List.forall_mem_singleton.2 h.2.2.2.1
  | _ :: r, _, h => List.forall_mem_cons.2 ⟨h.1.2.2.2.1, chain_k r _ h.2.2.2.2⟩
open RecursiveGate in
/-- End result under the test: each row under the key is the gate's shape, and the one-row coding fact gives 2^-132 a round -/
theorem know_K [Fintype HiddenFolds.Cl] {key k S} (t : countK key k S = true) {s} (m : s ∈ S) : Sx.un (shOf s.e) = some (shU s.e) ∧ ∃ h z, (∀ x ∈ (RecursiveGate.shSeven s.e).l0 :: (RecursiveGate.shSeven s.e).ls, x.MutualRow) → ∃ M, type_of% (@know_shape _ s.e M h z) := by
  obtain ⟨p, b, h⟩ := of_decide_eq_true (List.all_eq_true.1 (Bool.and_eq_true_iff.1 t).2 s.e (List.mem_eraseDups.2 (List.mem_map_of_mem (Array.mem_toList_iff.2 m))))
  replace p : ¬ s.e[3]! / 2 % 2 = 1 := by omega
  obtain ⟨w, u, -⟩ := shOf_u p b; have o := (shB_ok b).2.1; rw [Sx.Ok, u] at o; obtain ⟨x, y⟩ := Sx.un_s u
  rw [show Sx.s (shOf s.e) = (shU s.e).s by unfold shOf; rw [if_neg p]; dsimp only; split <;> rfl] at x y
  obtain rfl : w = shU s.e := show Shw.mk w.s w.l0 w.ls = ⟨(shU s.e).s, (shU s.e).s.lv.headD _, (shU s.e).s.lv.tail⟩ by rw [← y, x]; rfl
  exact ⟨u, h, o.1.2, fun M => have M := fun x v => (M x v).all (by obtain ⟨n, q, rfl⟩ := (List.mem_map (l := _ :: _) (f := reSeven)).1 v; exact chain_k _ _ o.1.1 n q); ⟨M, know_shape M h o.1.2⟩⟩
#print axioms know_K
#print axioms mutual_row_of
end RecursiveVerifier
