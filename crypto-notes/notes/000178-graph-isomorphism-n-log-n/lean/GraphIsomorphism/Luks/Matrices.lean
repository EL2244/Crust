import GraphIsomorphism.Luks.Main
import GraphIsomorphism.Luks.Sorting

/-!
# Luks's recursion for matrices (Theorem 11.2)

In a group of Young type, the free permutations of the columns do not count towards the thickness. The recursion runs
with blocks that consist of rows. When it gets down to one row, it sorts the columns, and runs a second time on their
classes, whose movement is determined by that of the rows.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv PermGroups Pointwise

section
variable {V U L : Type} [DecidableEq V] [MulAction (Perm V) U]

/-- The strings are written on a window in `U × V`, with rows in `U` and columns in `V`. The kernel of `G` on `D` moves
no row, and it is a Young subgroup (Definition 11.1). -/
structure YoungType (G : Subgroup (Perm V)) (W : Finset (U × V)) (D : Finset V) : Prop where
  window : Invariant G W
  invariant : Invariant G D
  still : ∀ g ∈ fixing G D, ∀ p ∈ W, g • p.1 = p.1
  young : IsYoung (fixing G D)

variable {G H : Subgroup (Perm V)} {W W' : Finset (U × V)} {D : Finset V}

/-- **Lemma 11.3.** A subgroup whose kernel is cut out by a string is again of Young type. -/
theorem YoungType.mono (h : YoungType G W D) (cut : CutByString W (fixingSubgroup _ (D : Set V)) G H) (sub : W' ⊆ W)
    (inv : Invariant H W') : YoungType H W' D := by
  have le : fixing H D ≤ fixing G D := fixing_mono cut.le le_rfl
  refine ⟨inv, h.invariant.mono cut.le, fun g hg p hp => h.still g (le hg) p (sub hp), fun g hg v => ?_⟩
  have mem := h.young g (le hg) v
  refine ⟨cut.mem _ mem.1 mem.2 fun p hp => ?_, mem.2⟩
  obtain ⟨k, hk, eq⟩ : ∃ k ∈ fixing H D, k p.2 = swap v (g v) p.2 := by
    rw [swap_apply_def]
    split_ifs with eq eq
    exacts [⟨g, hg, by rw [eq]⟩, ⟨g⁻¹, inv_mem hg, by simp [eq]⟩, ⟨1, one_mem _, rfl⟩]
  exact ⟨k, hk.1, hk.2, Prod.ext ((h.still k (le hk) p hp).trans (h.still _ mem p hp).symm) eq⟩

/-- Every group is of Young type if `D` is everything. -/
theorem youngType_univ [Fintype V] (inv : Invariant G W) : YoungType G W Finset.univ := by
  have one {g} (hg : g ∈ fixing G (Finset.univ : Finset V)) : g = 1 :=
    Equiv.ext fun v => (mem_fixing.1 hg).2 v (Finset.mem_univ v)
  refine ⟨inv, invariant_univ, fun g hg p _ => by rw [one hg, one_smul], fun g hg v => ?_⟩
  rw [one hg, Perm.one_apply, swap_self]
  exact one_mem _

/-- So is a group that permutes the points outside `D` freely, on the matrix with rows `D`. -/
theorem youngType_rows [Fintype V] (inv : Invariant G D) (free : ∀ a ∉ D, ∀ b ∉ D, swap a b ∈ G) :
    YoungType G (D ×ˢ Finset.univ) D := by
  refine ⟨inv.rows, inv, fun g hg p hp => (mem_fixing.1 hg).2 _ (Finset.mem_product.1 hp).1, fun g hg v => ?_⟩
  by_cases hv : v ∈ D
  · rw [show g v = v from (mem_fixing.1 hg).2 v hv, swap_self]
    exact one_mem _
  have hv' : g v ∉ D := mt (inv.smul_mem_iff hg.1).1 hv
  exact mem_fixing.2 ⟨free _ hv _ hv', fun p hp =>
    swap_apply_of_ne_of_ne (fun eq => hv (eq ▸ hp)) fun eq => hv' (eq ▸ hp)⟩

/-- The letters in the column `v` of the window. -/
def column [DecidableEq L] (W : Finset (U × V)) (x : U × V → L) (v : V) : Finset L :=
  ({p ∈ W | p.2 = v} : Finset _).image fun p => x p

/-- Within one row, a matrix is a string on the columns. -/
theorem isos_of_one_row [DecidableEq L] (inv : Invariant G W) (row : ∀ p ∈ W, ∀ q ∈ W, p.1 = q.1) (x y : U × V → L) :
    isos (G : Set (Perm V)) W x y = (G : Set (Perm V)) ∩ colorIsos (fun v => column W x v) fun v => column W y v := by
  have single (z : U × V → L) {p} (hp : p ∈ W) : column W z p.2 = {z p} := by
    rw [column, show {q ∈ W | q.2 = p.2} = {p} from Finset.eq_singleton_iff_unique_mem.2 ⟨by simpa using hp, fun q hq =>
      Prod.ext (row q (Finset.mem_filter.1 hq).1 p hp) (Finset.mem_filter.1 hq).2⟩, Finset.image_singleton]
  refine Set.ext fun g => and_congr_right fun hg => ⟨fun h v => Finset.ext fun l => ?_, fun h p hp =>
    Finset.singleton_inj.1 ((single y (inv g hg p hp)).symm.trans ((h p.2).trans (single x hp)))⟩
  simp only [column, Finset.mem_image, Finset.mem_filter]
  rw [(MulAction.surjective g).exists]
  refine exists_congr fun p => ?_
  rw [inv.smul_mem_iff hg, show (g • p).2 = g v ↔ p.2 = v from g.injective.eq_iff]
  exact and_congr_right fun hp => by rw [h p hp.1]

end

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V U L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (U a)] [∀ a, Fintype (U a)] [∀ a, DecidableEq (U a)]
  [∀ a, MulAction (Perm (V a)) (U a)] [∀ a, Coded (L a)] {I : ∀ a, Instance (V a) (U a × V a) (L a)}
  {D : ∀ a, Finset (V a)} {c : ℕ} {d n t query : α → ℕ}

/-- **Theorem 11.2.** An instance of Young type costs as much as `d ^ O(log n)` queries, and none of them is larger than
the thickness of the group on `D`. -/
theorem Luks.matrices (schreier : Schreier) (res : Resources O e d n t query) (hV : Listed e V) (hU : Listed e U)
    (act : PAct e V U) (hI : PTime e I) (hD : PTime e D)
    (size : ∀ a, Fintype.card (U a × V a) ≤ n a ∧ Fintype.card (V a) ≤ n a)
    (young : ∀ a, YoungType (I a).group (I a).window (D a)) (tame : ∀ a, Tame c (d a) (n a) (induced (I a).group (D a)))
    (thin : ∀ a, thickness (induced (I a).group (D a)) ≤ t a) :
    Computes O e (fun a => (query a + 1) * factor c (d a) (n a) ^ 3) fun a => (I a).solution := by
  have two (a) : 2 ≤ factor c (d a) (n a) := two_le_factor (res.two a)
  have res' : Resources O e d n t fun a => (query a + 1) * factor c (d a) (n a) :=
    ⟨res.ptime, res.two, res.time, res.oracle.mono (fun _ => le_rfl) fun a => by nlinarith [two a],
      (res.price.add (.const 1)).mul (res.time.pow _)⟩
  refine (down_to_rows schreier (D := D) (row := fun _ => fibers fun p => p.1) res' (hU.prod hV) (act.prod .self) hI
    (by unfold fibers; polytime) (fun a => (size a).1) (fun a => (young a).window) (fun a => (young a).invariant)
    (fun _ g _ _ _ _ _ eq => fibers_eq_iff.2 (congrArg (g • ·) (fibers_eq_iff.1 eq)))
    (fun a g hg p hp => fibers_eq_iff.2 ((young a).still g hg p hp)) tame thin ?_).mono fun a => ?_
  swap
  · rw [pow_succ, ← Nat.mul_assoc, pow_two, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.lt_mul_iff_one_lt_right (by nlinarith [two a])).2 (two a))
  -- Within one row, sort the columns, and run the recursion again on their classes.
  let Leaf := With fun a (J : Instance (V a) (U a × V a) (Finset (U a × V a))) =>
    Admitted ⟨(I a).group, (I a).window, fibers fun p => p.1, fixingSubgroup _ (D a : Set (V a))⟩ J.group J.window []
  have young' (p : Leaf) : YoungType p.1.2.group p.1.2.window (D p.1.1) :=
    (young _).mono p.2.cut p.2.subset p.2.invariant
  have sections (p : Leaf) :
      IsSection (induced p.1.2.group (Sorting.classes p.1.2.group (D p.1.1))) (induced (I p.1.1).group (D p.1.1)) :=
    isSection_induced_induced p.2.cut.le (young _).invariant fun _ hg =>
      Finset.forall_mem_image.2 fun _ _ => invariant_orb.smul_eq hg
  refine Computes.congr ?_ fun p => isos_of_one_row p.2.invariant
    (fun q hq q' hq' => fibers_eq_iff.1 (p.2.rows q hq q' hq' nofun)) p.1.2.x p.1.2.y
  refine Sorting.computes (by polytime) (by polytime) (by polytime) (by polytime) (fun p => (young' p).invariant)
    (fun p => (young' p).young) ?_
  exact strings schreier (res.pull (fun p : Leaf => p.1.1) (by input)) (.coeFinset (by polytime)) .self
    (Sorting.ptime_quotient (by polytime) (by polytime) (by polytime) (by polytime) fun p => (young' p).invariant)
    (fun p => (Fintype.card_coe _).trans_le (Finset.card_image_le.trans (size _).2)) (fun _ => invariant_univ)
    (fun p => (sections p).tame (tame _)) fun p => (sections p).thickness_le.trans (thin _)

end GraphIsomorphism
