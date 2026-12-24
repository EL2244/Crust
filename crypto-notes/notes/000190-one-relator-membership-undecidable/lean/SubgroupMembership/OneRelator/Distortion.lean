import SubgroupMembership.Decidable.Chordal
import SubgroupMembership.OneRelator.FreeByCyclic

/-!
# The word problem and distortion (Section 3)

Free groups have decidable membership, and so `E ≅ F₃ ⋊ ℤ` has a decidable word problem. A computable bound on the
distortion of a subgroup would then decide membership by a bounded search.
-/

namespace SubgroupMembership

open Function
open FreeGroup (evalWord)

/-- A free group has no finitely generated subgroup with undecidable membership. So the subgroup in
`OrbitUndecidable` is not finitely generated. -/
theorem not_hasUndecidableSubgroup_free (r : ℕ) : ¬HasUndecidableSubgroup (F r) := fun h => by
  let ι : F r →* ArtinGroup (⊥ : SimpleGraph (Fin r)) := FreeGroup.lift .of
  let π : ArtinGroup (⊥ : SimpleGraph (Fin r)) →* F r := ArtinGroup.lift .of fun _ _ => False.elim
  have : π.comp ι = .id _ := FreeGroup.ext_hom _ _ fun i => by simp [π, ι]
  have chordal : IsChordal (⊥ : SimpleGraph (Fin r)) := fun n long ⟨f⟩ =>
    f.map_adj_iff.2 (show (SimpleGraph.cycleGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ by simp [cycle_adj])
  exact (h.of_injective ι (LeftInverse.injective (g := π) (DFunLike.congr_fun this))).not_decidable
    chordal.hasDecidablePaths.subgroupMembership

/-- The word problem of `E` is decidable, so Theorem 1.1 does not hold by way of the trivial subgroup. -/
theorem E.wordProblem_decidable : ¬HasUndecidableMembership ({1} : Set E) := by
  rintro ⟨m, x, hard⟩
  obtain ⟨φ, ⟨e⟩⟩ := E.freeByCyclic
  obtain ⟨n, ⟨y⟩⟩ := Group.fg_iff_nonempty_finite_generators.1 (inferInstance : Group.FG (F 3))
  have free : ComputablePred (MembershipProblem y.val {1}) :=
    by_contra fun no => not_hasUndecidableSubgroup_free 3 ⟨⊥, ⟨∅, by simp⟩, n, y, no⟩
  let letter (l : Fin m × Bool) := e (cond l.2 (x.val l.1) (x.val l.1)⁻¹)
  -- the part in `F₃`, as a word
  choose u hu using fun l => exists_word y (letter l).left
  choose v hv using fun p : (Fin m × Bool) × Fin n × Bool =>
    exists_word y (φ (letter p.1).right (cond p.2.2 (y.val p.2.1) (y.val p.2.1)⁻¹))
  let left : Word m → Word n := List.foldr (fun l w => u l ++ w.flatMap fun k => v (l, k)) []
  have computed : Primrec left := .list_foldr .id (.const []) (Primrec.list_append.comp
    ((Primrec.dom_finite u).comp (Primrec.fst.comp .snd)) (.list_flatMap (Primrec.snd.comp .snd)
      ((Primrec.dom_finite v).comp (.pair (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd)).to₂)).to₂
  have acts (l) (w : Word n) : evalWord y.val (w.flatMap fun k => v (l, k)) = φ (letter l).right (evalWord y.val w) := by
    induction w with
    | nil => simp
    | cons k w ih => simpa [hv, -Bool.cond_eq_ite] using ih
  have spells (w) : evalWord y.val (left w) = (e (evalWord x.val w)).left := by
    induction w with
    | nil => simp [left]
    | cons l w ih => simp [left, hu, acts, letter, ← ih, -Bool.cond_eq_ite]
  -- the part in `ℤ`, as a power of a free generator
  let power : E →* F 3 := (zpowersHom _ (.of 0)).comp (SemidirectProduct.rightHom.comp e.toMonoidHom)
  have first := ComputablePred.computable_of_manyOneReducible (p := fun w => evalWord y.val (left w) = 1)
    ⟨left, computed.to_comp, fun _ => .rfl⟩ free
  have second := ComputablePred.computable_of_manyOneReducible
    (membershipProblem_reduces (fun i => power (x.val i)) y {1}) free
  rw [ComputablePred.computable_iff] at first second
  obtain ⟨⟨f, hf, first⟩, g, hg, second⟩ := And.intro first second
  refine hard (ComputablePred.computable_iff.2 ⟨fun w => f w && g w, Primrec.and.to_comp.comp hf hg, funext fun w => ?_⟩)
  rw [Bool.and_eq_true, ← congrFun first w, ← congrFun second w, spells]
  have split (g) : g = 1 ↔ (e g).left = 1 ∧ (e g).right = 1 := e.map_eq_one_iff.symm.trans SemidirectProduct.ext_iff
  rw [MembershipProblem, MembershipProblem, ← FreeGroup.map_evalWord, Set.mem_singleton_iff, split]
  simp [power, IsMulTorsionFree.zpow_eq_one_iff_right (show (.of 0 : F 3) ≠ 1 by decide)]

open Complexity in
/-- If the word problem is decidable and membership in `⟨z⟩` is not, no computable function bounds the distortion. -/
theorem not_computable_distortion {G : Type} [Group G] {m k : ℕ} (x : Group.Generators G (Fin m)) (z : Fin k → G)
    (words : ComputablePred (MembershipProblem x.val {1}))
    (hard : ¬ComputablePred (MembershipProblem x.val (Subgroup.closure (Set.range z)))) {f : ℕ → ℕ} (hf : Computable f) :
    ∃ w, evalWord x.val w ∈ Subgroup.closure (Set.range z) ∧
      ∀ u, evalWord z u = evalWord x.val w → f w.length < u.length := by
  by_contra! bounded
  obtain ⟨τ, hτ, eq⟩ := exists_translation (fun i => (z i)⁻¹) x
  let upTo (n : ℕ) : List (Word k) :=
    (fun L => [] :: L.flatMap fun u => (Finset.univ.toList (α := Fin k × Bool)).map (· :: u))^[n] [[]]
  have listed : Primrec upTo := .nat_iterate .id (.const _) (Primrec.list_cons.comp (.const []) (.list_flatMap .snd
    (Primrec.list_map (.const _) (Primrec.list_cons.comp .snd (Primrec.snd.comp .fst)).to₂).to₂)).to₂
  have complete (n) (u : Word k) (short : u.length ≤ n) : u ∈ upTo n := by
    induction n generalizing u with
    | zero => simpa [upTo] using short
    | succ n ih =>
      simp only [upTo, Function.iterate_succ_apply']
      cases u with
      | nil => simp
      | cons l u => simpa using ih u (by simpa using short)
  have inverse (u : Word k) : evalWord x.val (τ u.reverse) = (evalWord z u)⁻¹ := by
    rw [eq]
    induction u with
    | nil => simp
    | cons l u ih => rcases l with ⟨i, _ | _⟩ <;> simp [ih]
  have member (u : Word k) : evalWord z u ∈ Subgroup.closure (Set.range z) := by
    induction u with
    | nil => simp
    | cons l u ih =>
      have := Subgroup.subset_closure (Set.mem_range_self (f := z) l.1)
      rcases l with ⟨i, _ | _⟩ <;> simpa using mul_mem (by simpa using this) ih
  replace words := computablePred_iff_isDecidable.1 words
  have := hf.turingComputable
  have := listed.to_comp.turingComputable
  have := hτ.to_comp.turingComputable
  have search : IsDecidable {w : Word m | ∃ u ∈ upTo (f w.length), MembershipProblem x.val {1} (τ u.reverse ++ w)} := by
    computable
  refine hard (computablePred_iff_isDecidable.2 (search.congr fun w => ?_))
  simp only [MembershipProblem, Set.mem_ofPred_eq, Set.mem_singleton_iff, FreeGroup.evalWord_append, inverse,
    inv_mul_eq_one, SetLike.mem_coe]
  exact ⟨fun h => let ⟨u, hu, short⟩ := bounded w h; ⟨u, complete _ u short, hu⟩, fun ⟨u, _, hu⟩ => hu ▸ member u⟩

/-- **Section 3.** No computable function bounds the distortion of an undecidable subgroup of `E`. -/
theorem E.distortionNotComputable : DistortionNotComputable := fun _ _ x z ⟨_, y, hard⟩ _ =>
  not_computable_distortion x z (by_contra fun no => E.wordProblem_decidable ⟨_, x, no⟩)
    fun easy => hard (.computable_of_manyOneReducible (membershipProblem_reduces y.val x _) easy)

end SubgroupMembership
