import SymmetricActions.Rotation.Refutations

/-! # The rule that comes from counting can be used in a refutation

Take a square of cells that meet no named cluster. If a cluster in one of them fails a premise of the rule, we name it and are
done. Otherwise `derives_link` gives a cluster that satisfies a conclusion, and we name that one. -/

noncomputable section
namespace SymmetricActions
open Equiv Complexity Formula Filter

variable {r : ℕ} {c : Condition}

/-- What `Model.link` asks of the cluster `β`. -/
def Link.premise (l : Link r) (β : ℕ) : Bool × Fin r → Atom
  | (true, i) => rotates (l.u (some i)) β (l.u none) (l.S i)
  | (false, i) => rotates (l.u' (some i)) β (l.u' none) l.T

/-- What it may conclude about `β`. -/
def Link.conclusion (l : Link r) (β : ℕ) (i : Fin r × Fin r) : Atom :=
  rotates β (l.u (some i.1)) (l.u' (some i.2)) (insert l.v (l.S i.1))

section
variable {α : Type} {e : α → Tree} {n ζ y : α → ℕ} {I : Type} [Fintype I] [Coded I]

/-- The meaning of an atom when the name `m` stands for the cluster `β`. -/
def Scene.meansFor (s : Scene e n ζ y) (m : ℕ) (A : I → Atom) (a : α) (β : Cluster (n a) (ζ a)) (x : I) : Formula (n a) :=
  ((s.extend fun a => Cluster (n a) (ζ a)).withCluster m .var).means (A x) ⟨a, β⟩

@[ptime] theorem Scene.ptime_meansFor (s : Scene e n ζ y) (m : ℕ) (A : I → Atom) : PTime e (s.meansFor m A) :=
  .lam s.listed (.pi_const fun _ => Scene.ptime_means ..)

variable {room : ℕ} {s : Scene e n ζ y} {X Y : ∀ a, Formula (n a)} {V : ∀ a, Spot r (n a) → Fin (y a)} {A : I → Atom}
  (h : Situation r room c s X Y) (valid : c.Valid) (hV : PTime e V)
  (free : ∀ a x, ∀ j < c.clusters, ∀ k, s.cluster j a k ∉ s.cell a (V a x))
include h valid hV free

/-- If no new cluster can fail any of these atoms, then every free cell has a cluster that satisfies them all. -/
theorem Situation.all_satisfy (fails : ∀ x, (c.newCluster.deny (A x)).RefutedWith r room) :
    Derives e X fun a =>
      Y a ⋎ ⋀ x, ⋁ β : {β // Fits β (s.cell a (V a x))}, s.survives a β.1 ⋏ all (s.meansFor c.clusters A a β.1) := by
  have hn := s.ptime_n
  have hC := s.listed
  have hY := h.explicit
  refine .or_all h.supply.source hY (by ptime) ?_
  refine .cases (.weaken (h.supply.pull Sigma.fst (ptree_ext (ι := fun a => Spot r (n a)))) fun p => .at' (V p.1 p.2))
    (by ptime) (by ptime) ?_
  have hβ := (PTime.var (e := ext e fun a => Spot r (n a))
    (ι := fun p => {β : Cluster (n p.1) (ζ p.1) // Fits β (s.cell p.1 (V p.1 p.2))})).subtypeVal
  have named := ((h.extend fun a => Spot r (n a)).extend
    fun p => {β : Cluster (n p.1) (ζ p.1) // Fits β (s.cell p.1 (V p.1 p.2))}).newCluster valid hβ
    fun p => ⟨V p.1.1 p.1.2, p.2.2, free p.1.1 p.1.2⟩
  have each := Derives.each fun x => fails x (named.deny _)
  exact (Derives.refl named.supply.source).give
    (.or_all named.supply.source named.explicit (.app _ _ (s.ptime_meansFor c.clusters A).weaken.weaken hβ) each)
    fun p => .cases fun | true => .right .inl | false => .any false (.any p.2 (.and (.left .right) (.right .rfl)))

/-- If no new cluster can satisfy any of these atoms, then none in a free cell does. -/
theorem Situation.none_satisfies (gives : ∀ x, (c.newCluster.assert (A x)).RefutedWith r room)
    (some : Derives e X fun a =>
      ⋁ β : {β // ∃ x, Fits β (s.cell a (V a x))}, s.survives a β.1 ⋏ any (s.meansFor c.clusters A a β.1)) :
    Derives e X Y := by
  have hn := s.ptime_n
  have hC := s.listed
  have hX := h.supply.source
  have named := (h.extend fun a => {β // ∃ x, Fits β (s.cell a (V a x))}).newCluster valid PTime.var.subtypeVal
    fun p => p.2.2.elim fun x fits => ⟨_, fits, free _ x⟩
  have hA : PTime (ext e fun a => {β // ∃ x, Fits β (s.cell a (V a x))}) fun p => any (s.meansFor c.clusters A p.1 p.2.1) := by
    ptime
  have each := Derives.each fun x => gives x ((named.assume hA).assert _)
  have finish := (named.assumed hA).cases (.const _) named.explicit each
  exact some.cases (by ptime) h.explicit
    (finish.strengthen fun _ => .and (.and .left (Entails.right.trans .left)) (Entails.right.trans .right))

omit valid hV in
theorem Situation.square (l : Link r) (known : ∀ i, l.u i < c.clusters ∧ l.u' i < c.clusters) (a : α)
    (distinct : Function.Injective (V a)) :
    Square (s.base a) (fun i => s.cluster (l.u i) a) (fun i => s.cluster (l.u' i) a) fun x => s.cell a (V a x) where
  first i j ne := h.apart a _ (known i).1 _ (known j).1 (l.distinct.1.ne ne)
  second i j ne := h.apart a _ (known i).2 _ (known j).2 (l.distinct.2.1.ne ne)
  both i j := h.apart a _ (known i).1 _ (known j).2 (l.distinct.2.2 i j)
  outside x i k := ⟨free a x _ (known i).1 k, free a x _ (known i).2 k⟩
  cells _ _ p hp hp' := distinct (h.cells a _ _ p hp hp')
  inside _ out := ⟨fun i k eq => out (eq ▸ h.cluster_mem a _ (known i).1 k),
    fun i k eq => out (eq ▸ h.cluster_mem a _ (known i).2 k), fun _ mem => out (h.cell_subset a _ mem)⟩

end

theorem Condition.Refutable.of_link (pos : 0 < r) (valid : c.Valid) (l : Link r)
    (known : ∀ i, l.u i < c.clusters ∧ l.u' i < c.clusters)
    (fails : ∀ x, (c.newCluster.deny (l.premise c.clusters x)).Refutable r)
    (gives : ∀ x, (c.newCluster.assert (l.conclusion c.clusters x)).Refutable r) : c.Refutable r := by
  filter_upwards [eventually_all.2 fails, eventually_all.2 gives, eventually_ge_atTop c.clusters]
    with room fails gives le α e n ζ y s X Y h
  obtain ⟨V, hV, free⟩ := h.exists_free_cells le
  have hn := s.ptime_n
  have hC := s.listed
  have hΓ : PTime e fun a => ⋀ x, ⋁ β : {β // Fits β (s.cell a (V a x))},
    s.survives a β.1 ⋏ all (s.meansFor c.clusters (l.premise c.clusters) a β.1) := by ptime
  refine (h.all_satisfy valid hV (fun a => (free a).2) fails).or_cases (h.assumed h.explicit)
    ((h.assume hΓ).none_satisfies valid hV (fun a => (free a).2) gives ((h.assumed hΓ).trans ?_))
  have old (i) : (l.u i = c.clusters) = False ∧ (l.u' i = c.clusters) = False := by simp [(known i).1.ne, (known i).2.ne]
  have few := Few.image (point := fun a i => s.point i a) s.ptime_point
  have link := derives_link (u := fun a i => s.cluster (l.u i) a) (u' := fun a i => s.cluster (l.u' i) a)
    (V := fun a x => s.cell a (V a x)) (E := fun a i => (l.S i).image (s.point · a))
    (Φ := fun a β => s.survives a β ⋏ all (s.meansFor c.clusters (l.premise c.clusters) a β))
    hn s.ptime_base (s.ptime_point l.v) hΓ (hn.nthRoot r) (.pi_const fun _ => s.ptime_cluster _) (by ptime) (by ptime)
    (few l.T) (fun a => Nat.lt_pow_nthRoot_add_one pos.ne' _) (fun a => h.square (fun a => (free a).2) l known a (free a).1)
    (fun _ x => .at' x) (fun a β i => (Entails.right.trans (.at' (false, i))).trans ?second)
    (.pi_const fun _ => s.ptime_cluster _) (fun _ => few _) (fun _ _ _ le => Finset.image_subset_image (l.grows le))
    (fun _ i => Finset.image_subset_image (l.within i)) fun a β i => (Entails.right.trans (.at' (true, i))).trans ?first
  refine link.weaken fun a => .cases fun β =>
    .any β (.and (Entails.left.trans .left) (Entails.right.trans (.cases fun x => .any x ?conclusion)))
  -- The atoms mean the claims of `derives_link`.
  all_goals
    simp only [Scene.meansFor, Link.premise, Link.conclusion, Scene.means_rotates]
    simp only [Scene.withCluster, Scene.extend, old, ite_true, ite_false, Finset.image_insert, Entails.rfl]

end SymmetricActions
