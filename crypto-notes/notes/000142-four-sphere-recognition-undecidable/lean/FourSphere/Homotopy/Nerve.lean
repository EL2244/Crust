import FourSphere.Homotopy.Marking
import FourSphere.Homotopy.Gluing

/-!
# The fundamental group from a good cover

Cover a space by simply connected open sets with connected overlaps. Its fundamental group then has one generator for
each overlap outside a spanning tree, and one relation for each triple overlap.
-/
noncomputable section

namespace FourSphere

open Set Function Holonomy

variable {ι E G : Type} [TopologicalSpace E] [Group G] {X : Set E} {U : ι → Set E} {g : ι → ι → G}

/-- A cover by simply connected open sets, any two of which are disjoint or have a path connected intersection. -/
structure IsGoodCover (X : Set E) (U : ι → Set E) : Prop where
  isOpen : ∀ i, IsOpenIn (U i) X
  cover : ∀ x ∈ X, ∃ i, x ∈ U i
  simplyConnected : ∀ i, IsSimplyConnected (U i)
  connected : ∀ i j, (U i ∩ U j).Nonempty → IsPathConnected (U i ∩ U j)

theorem IsGoodCover.of_convex {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Set V} {U : ι → Set V}
    (isOpen : ∀ i, IsOpen (U i)) (convex : ∀ i, Convex ℝ (U i)) (nonempty : ∀ i, (U i).Nonempty)
    (cover : ∀ x, x ∈ X ↔ ∃ i, x ∈ U i) : IsGoodCover X U :=
  ⟨fun i => .of_isOpen (isOpen i) fun x hx => (cover x).2 ⟨i, hx⟩, fun x => (cover x).1,
    fun i => (convex i).isSimplyConnected (nonempty i), fun i j => ((convex i).inter (convex j)).isPathConnected⟩

/-- The elements `g i j` satisfy the relation of each triple overlap. -/
def IsCocycle (U : ι → Set E) (g : ι → ι → G) : Prop :=
  ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j * g j k = g i k

/-- On `U i` the holonomy has the potential `a i`, and `g i j` is the quotient of two of these potentials. -/
structure Holonomy.HasPotentials (m : Holonomy X G) (U : ι → Set E) (a : ι → E → G) (g : ι → ι → G) : Prop where
  hol : ∀ i {x y : X} (p : Path x y), (∀ t, ↑(p t) ∈ U i) → m.hol p = (a i x)⁻¹ * a i y
  change : ∀ i j x, x ∈ U i → x ∈ U j → a i x = g i j * a j x

/-- A spanning tree of the graph of overlaps. -/
structure IsSpanningTree (U : ι → Set E) (root : ι) (parent : ι → ι) : Prop where
  meet : ∀ i, (U (parent i) ∩ U i).Nonempty
  parent_root : parent root = root
  depth : ∃ n, ∀ i, parent^[n] i = root

namespace IsSpanningTree

variable {root : ι} {parent : ι → ι}

omit [TopologicalSpace E]

theorem induction (tree : IsSpanningTree U root parent) {P : ι → Prop} (base : P root) (step : ∀ i, P (parent i) → P i)
    (i : ι) : P i := by
  obtain ⟨n, hn⟩ := tree.depth
  replace hn := hn i
  induction n generalizing i with
  | zero => exact (show i = root from hn) ▸ base
  | succ n ih => exact step i (ih _ hn)

/-- Labels on the edges of a tree are the quotients of labels on its vertices. -/
theorem exists_primitive (tree : IsSpanningTree U root parent) {e : ι → G} (one : e root = 1) :
    ∃ b : ι → G, ∀ i, b (parent i) * e i = b i := by
  let b (n : ℕ) : ι → G := n.rec 1 fun _ b i => b (parent i) * e i
  have stable (n : ℕ) : ∀ i, parent^[n] i = root → b (n + 1) i = b n i := by
    induction n with
    | zero => rintro i (rfl : i = root); exact (one_mul _).trans one
    | succ n ih => exact fun i hi => congrArg (· * e i) (ih _ hi)
  obtain ⟨n, hn⟩ := tree.depth
  exact ⟨b n, fun i => stable n i (hn i)⟩

end IsSpanningTree

namespace Holonomy.HasPotentials

variable {m : Holonomy X G} {a : ι → E → G}

theorem isCocycle (h : m.HasPotentials U a g) : IsCocycle U g := fun i j k x hi hj hk =>
  mul_right_cancel (b := a k x) <| by
    rw [mul_assoc, ← h.change j k x hj hk, ← h.change i j x hi hj, h.change i k x hi hk]

/-- Reading a loop whose four quarters lie in four sets of the cover. -/
theorem reads (h : m.HasPotentials U a g) {x : X} (p : Path x x) {γ : ℝ → E} (curve : p.curve = γ) {i j k l : ι}
    (hi : ∀ t ∈ Icc 0 (1 / 4), γ t ∈ U i) (hj : ∀ t ∈ Icc (1 / 4) (1 / 2), γ t ∈ U j)
    (hk : ∀ t ∈ Icc (1 / 2) (3 / 4), γ t ∈ U k) (hl : ∀ t ∈ Icc (3 / 4) 1, γ t ∈ U l) :
    m.Reads γ (g i j * g j k * g k l * g l i) := by
  have hγ : IsMap γ univ X := curve ▸ .of_continuous p.continuous_curve fun t _ => p.curve_mem t
  obtain ⟨F, hF⟩ := (convex_univ.isSimplyConnected (univ_nonempty (α := ℝ))).exists_potential (m.comap hγ)
  have step {s t : ℝ} {i j : ι} (le : s ≤ t) (hi : ∀ u ∈ Icc s t, γ u ∈ U i) (hj : γ t ∈ U j) :
      g i j = a i (γ s) * ((F s)⁻¹ * F t) * (a j (γ t))⁻¹ := by
    let q := (convex_Icc s t).path ⟨s, le_rfl, le⟩ ⟨t, le, le_rfl⟩
    have short : (F s)⁻¹ * F t = (a i (γ s))⁻¹ * a i (γ t) :=
      (hF _ _ (q.mono (subset_univ _))).symm.trans (h.hol i ((q.mono _).image hγ) fun u => hi (q u) (q u).2)
    rw [short, h.change i j _ (hi t ⟨le, le_rfl⟩) hj]
    group
  have ends : γ 1 = γ 0 := by simp [← curve, Path.curve]
  have whole : m.hol p = (F 0)⁻¹ * F 1 :=
    (m.hol_congr fun t => by simp [← curve]).trans (hF _ _ (convex_univ.path ⟨0, trivial⟩ ⟨1, trivial⟩))
  refine ⟨x, p, curve, isConj_iff.2 ⟨a i (γ 0), ?_⟩⟩
  rw [step (by norm_num) hi (hj _ (by norm_num)), step (by norm_num) hj (hk _ (by norm_num)),
    step (by norm_num) hk (hl _ (by norm_num)), step (by norm_num) hl (ends ▸ hi 0 (by norm_num)), whole, ends]
  group

end Holonomy.HasPotentials

namespace IsGoodCover

variable {root : ι} {parent : ι → ι} (good : IsGoodCover X U)
include good

/-- Every cocycle comes from a holonomy. -/
theorem exists_holonomy [Nonempty ι] (hg : IsCocycle U g) : ∃ (m : Holonomy X G) (a : ι → E → G),
    m.HasPotentials U a g := by
  choose! index mem using good.cover
  have change (i j x) (hi : x ∈ U i) (hj : x ∈ U j) : g i (index x) = g i j * g j (index x) :=
    (hg i j _ x hi hj (mem x ((good.isOpen i).subset hi))).symm
  obtain ⟨m, hm⟩ := exists_of_potentials good.isOpen good.cover (fun i x => g i (index x)) fun i j x hx =>
    ⟨univ, isOpen_univ, trivial, fun y _ hy => by simp [change i j x hx.1 hx.2, change i j y hy.1 hy.2, mul_assoc]⟩
  exact ⟨m, _, hm, change⟩

/-- Every holonomy comes from a cocycle, which can be made trivial on a spanning tree. -/
theorem exists_cocycle (tree : IsSpanningTree U root parent) (m : Holonomy X G) :
    ∃ a g, m.HasPotentials U a g ∧ ∀ i, g (parent i) i = 1 := by
  choose a ha using fun i => (good.simplyConnected i).exists_potential (m.restrict (good.isOpen i).subset)
  have constant (i j) : ∃ c, ∀ x, x ∈ U i → x ∈ U j → a i x = c * a j x := by
    by_cases ne : (U i ∩ U j).Nonempty
    · obtain ⟨y, hy⟩ := id ne
      refine ⟨a i y * (a j y)⁻¹, fun x hi hj => ?_⟩
      let p := (good.connected i j ne).path ⟨y, hy⟩ ⟨x, hi, hj⟩
      rw [mul_assoc, ← inv_mul_eq_iff_eq_mul]
      exact (ha i _ _ (p.mono inter_subset_left)).symm.trans (ha j _ _ (p.mono inter_subset_right))
    · exact ⟨1, fun x hi hj => (ne ⟨x, hi, hj⟩).elim⟩
  choose g hg using constant
  obtain ⟨b, hb⟩ := tree.exists_primitive (e := fun i => g (parent i) i) <| by
    obtain ⟨x, -, hx⟩ := tree.meet root
    simpa [tree.parent_root] using hg root root x hx hx
  exact ⟨fun i x => b i * a i x, fun i j => b i * g i j * (b j)⁻¹,
    ⟨fun i x y p mem => (ha i _ _ (p.restrict mem)).trans (by group), fun i j x hi hj => by rw [hg i j x hi hj]; group⟩,
    fun i => mul_inv_eq_one.2 (hb i)⟩

variable {m : Holonomy X G} {a : ι → E → G}

/-- If the cocycle generates the group, there are paths with every reading. -/
theorem exists_path (tree : IsSpanningTree U root parent) (h : m.HasPotentials U a g) (onTree : ∀ i, g (parent i) i = 1)
    (generate : ∀ S : Subgroup G, (∀ i j, (U i ∩ U j).Nonempty → g i j ∈ S) → ∀ c, c ∈ S) :
    ∀ (x y : X) (c : G), ∃ p : Path x y, m.hol p = c := by
  let Joins (i j : ι) (c : G) : Prop :=
    ∀ x : X, ↑x ∈ U i → ∀ y : X, ↑y ∈ U j → ∃ p : Path x y, m.hol p = (a i x)⁻¹ * c * a j y
  have refl (i) : Joins i i 1 := fun x hx y hy =>
    let p := (good.simplyConnected i).isPathConnected.path ⟨x, hx⟩ ⟨y, hy⟩
    ⟨p.mono (good.isOpen i).subset, by rw [mul_one]; exact h.hol i _ fun t => (p t).2⟩
  have symm {i j c} (hc : Joins i j c) : Joins j i c⁻¹ := fun x hx y hy =>
    let ⟨p, hp⟩ := hc y hy x hx
    ⟨p.symm, by simp [hp, mul_assoc]⟩
  have trans {i j k c d} (hc : Joins i j c) (hd : Joins j k d) : Joins i k (c * d) := fun x hx z hz =>
    let ⟨y, _, hy⟩ := tree.meet j
    let ⟨p, hp⟩ := hc x hx ⟨y, (good.isOpen j).subset hy⟩ hy
    let ⟨q, hq⟩ := hd ⟨y, (good.isOpen j).subset hy⟩ hy z hz
    ⟨p.trans q, by simp [hol_trans, hp, hq, mul_assoc]⟩
  have edge {i j} (ne : (U i ∩ U j).Nonempty) : Joins i j (g i j) := fun x hx z hz =>
    let ⟨y, hi, hj⟩ := ne
    let ⟨p, hp⟩ := refl i x hx ⟨y, (good.isOpen j).subset hj⟩ hi
    let ⟨q, hq⟩ := refl j ⟨y, (good.isOpen j).subset hj⟩ hj z hz
    ⟨p.trans q, by simp [hol_trans, hp, hq, h.change i j y hi hj, mul_assoc]⟩
  have down : ∀ i, Joins root i 1 := tree.induction (refl root) fun i hi => by
    simpa only [onTree, mul_one] using trans hi (edge (tree.meet i))
  have loops : ∀ c, Joins root root c :=
    generate { carrier := {c | Joins root root c}, one_mem' := refl root, mul_mem' := trans, inv_mem' := symm }
      fun i j ne => show Joins root root _ by simpa using trans (trans (down i) (edge ne)) (symm (down j))
  intro x y c
  obtain ⟨i, hi⟩ := good.cover x x.2
  obtain ⟨j, hj⟩ := good.cover y y.2
  simpa [mul_assoc] using trans (trans (symm (down i)) (loops (a i x * c * (a j y)⁻¹))) (down j) x hi y hj

/-- **The nerve theorem, for the fundamental group.** A group that is presented by the overlaps marks the space. -/
theorem exists_isMarking (tree : IsSpanningTree U root parent) (hg : IsCocycle U g) (onTree : ∀ i, g (parent i) i = 1)
    (generate : ∀ S : Subgroup G, (∀ i j, (U i ∩ U j).Nonempty → g i j ∈ S) → ∀ c, c ∈ S)
    (universal : ∀ (H : Type) [Group H] (h : ι → ι → H), IsCocycle U h → (∀ i, h (parent i) i = 1) →
      ∃ f : G →* H, ∀ i j, (U i ∩ U j).Nonempty → h i j = f (g i j)) :
    ∃ (m : Holonomy X G) (a : ι → E → G), m.IsMarking ∧ m.HasPotentials U a g := by
  have : Nonempty ι := ⟨root⟩
  obtain ⟨m, a, ha⟩ := good.exists_holonomy hg
  obtain ⟨base, hbase⟩ := (good.simplyConnected root).nonempty.mono (good.isOpen root).subset
  have paths := good.exists_path tree ha onTree generate
  refine ⟨m, a, ⟨⟨base, hbase⟩, fun eq => ?_, paths⟩, ha⟩
  obtain ⟨H, _, u, hu⟩ := (IsPathConnected.of_base ⟨base, hbase⟩ fun y => ⟨(paths _ y 1).choose⟩).exists_isMarking
  obtain ⟨b, h, hb, one⟩ := good.exists_cocycle tree u
  obtain ⟨f, hf⟩ := universal H h hb.isCocycle one
  choose! index mem using good.cover
  let c (x : E) : H := (f (a (index x) x))⁻¹ * b (index x) x
  have hc {i x} (hx : x ∈ U i) : c x = (f (a i x))⁻¹ * b i x := by
    have hx' := mem x ((good.isOpen i).subset hx)
    simp [c, ha.change _ i x hx' hx, hb.change _ i x hx' hx, hf _ i ⟨x, hx', hx⟩, mul_assoc]
  have factors {x y : X} (p : Path x y) : u.hol p = ((m.map f).gauge c).hol p :=
    ext_of_cover good.isOpen good.cover (fun i x y p hp => by
      simp [ha.hol i p hp, hb.hol i p hp, hc (p.source_mem hp), hc (p.target_mem hp), mul_assoc]) p
  exact hu.injective (by simp [factors, eq])

/-- If one set of the cover meets every overlap, the space is simply connected. -/
theorem isSimplyConnected (root : ι) (cone : ∀ i j, ∃ x, x ∈ U root ∧ x ∈ U i ∧ x ∈ U j) : IsSimplyConnected X := by
  obtain ⟨m, -, hm, -⟩ := good.exists_isMarking (G := Unit) (g := 1) (parent := fun _ => root)
    ⟨fun i => (cone i i).imp fun _ h => ⟨h.1, h.2.1⟩, rfl, 1, fun _ => rfl⟩ (fun _ _ _ _ _ _ _ => Subsingleton.elim _ _)
    (fun _ => rfl) (fun S _ c => Subsingleton.elim 1 c ▸ S.one_mem) fun H _ h hh one => ⟨1, fun i j _ => by
      obtain ⟨x, hr, hi, hj⟩ := cone i j
      simpa [one] using hh root i j x hr hi hj⟩
  exact hm.isSimplyConnected_iff.2 inferInstance

end IsGoodCover

end FourSphere
