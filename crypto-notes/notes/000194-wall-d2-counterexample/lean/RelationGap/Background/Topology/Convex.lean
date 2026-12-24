import Mathlib

/-!
# Convex spaces and affine simplices

Simplices, discs, the interval and their products are all convex spaces, in Mathlib's sense, and their convex combinations
are continuous. In such a space any points span an affine simplex.
-/

noncomputable section

open Convexity Topology
open Set.Icc (convexComb)

namespace RelationGap

variable {m n : ℕ}

@[inherit_doc] scoped notation "I" => unitInterval

/-! ## The standard simplex -/

/-- The standard n-simplex. -/
abbrev Δ (n : ℕ) : Type := stdSimplex ℝ (Fin (n + 1))

instance : Subsingleton (Δ 0) := inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))

/-- Its i-th vertex. -/
def vertex (i : Fin (n + 1)) : Δ n := stdSimplex.vertex i

/-- The inclusion of its i-th face. -/
def face (i : Fin (n + 2)) : C(Δ n, Δ (n + 1)) := ⟨_, stdSimplex.continuous_map i.succAbove⟩

@[simp] theorem vertex_apply (i j : Fin (n + 1)) : vertex i j = if j = i then 1 else 0 := Pi.single_apply i 1 j

@[simp] theorem face_vertex (i : Fin (n + 2)) (j : Fin (n + 1)) : face i (vertex j) = vertex (i.succAbove j) :=
  stdSimplex.map_vertex _ j

@[fun_prop] theorem Δ.continuous_coord (i : Fin (n + 1)) : Continuous fun x : Δ n => x i :=
  (continuous_apply i).comp continuous_subtype_val

/-- A point of the simplex, as the weights of a convex combination. -/
def Δ.weights (x : Δ n) : StdSimplex ℝ (Fin (n + 1)) :=
  ⟨Finsupp.equivFunOnFinite.symm x, x.2.1, by simp [Finsupp.sum_fintype]⟩

@[simp] theorem Δ.weights_apply (x : Δ n) (i : Fin (n + 1)) : x.weights.weights i = x i := rfl

/-- The simplex of points is the simplex of weights, on which Mathlib defines its singular simplices. -/
def Δ.homeomorph (n : ℕ) : Δ n ≃ₜ StdSimplex ℝ (Fin (n + 1)) where
  toFun := Δ.weights
  invFun w := ⟨w.weights, w.nonneg, by simpa [Finsupp.sum_fintype] using w.total⟩
  left_inv _ := rfl
  right_inv _ := by ext; rfl
  continuous_toFun := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.2 continuous_subtype_val
  continuous_invFun := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous.subtype_mk _

theorem Δ.homeomorph_symm_map (i : Fin (n + 2)) (w : StdSimplex ℝ (Fin (n + 1))) :
    (Δ.homeomorph (n + 1)).symm (w.map i.succAbove) = face i ((Δ.homeomorph n).symm w) :=
  Subtype.ext (congrArg (fun v => ⇑(Finsupp.mapDomain i.succAbove v)) (Finsupp.equivFunOnFinite.symm_apply_apply w.weights).symm)

/-! ## Convex spaces -/

/-- A convex space in which convex combinations are continuous. -/
class TopologicalConvexSpace (Z : Type) [TopologicalSpace Z] extends ConvexSpace ℝ Z where
  continuous_comb {n : ℕ} : Continuous fun p : (Fin (n + 1) → Z) × Δ n => p.2.weights.iConvexComb p.1

variable {X Y Z Z' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Z']
  [TopologicalConvexSpace Z] [TopologicalConvexSpace Z']

/-- The affine simplex with vertices `v`. -/
def affine (v : Fin (n + 1) → Z) : C(Δ n, Z) :=
  ⟨fun x => x.weights.iConvexComb v, (TopologicalConvexSpace.continuous_comb.comp' (Continuous.prodMk_right v) :)⟩

theorem continuous_affine {v : X → Fin (n + 1) → Z} {x : X → Δ n} (hv : Continuous v) (hx : Continuous x) :
    Continuous fun p => affine (v p) (x p) := (TopologicalConvexSpace.continuous_comb.comp' (hv.prodMk hx) :)

section ConvexSets

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V}

attribute [local instance] ConvexSpace.ofModule

private theorem isConvexSet (hs : Convex ℝ s) : IsConvexSet ℝ s :=
  .of_convexCombPair_mem fun _ _ ha hb hab _ hx _ hy => by simpa using hs hx hy ha hb hab

private theorem coe_comb (hs : IsConvexSet ℝ s) (v : Fin (n + 1) → s) (x : Δ n) :
    letI := ConvexSpace.subtype s hs
    (x.weights.iConvexComb v).1 = ∑ i, x i • (v i).1 := by simp [Finsupp.sum_fintype]

/-- A convex subset of a normed space is a convex space. -/
@[instance_reducible] def TopologicalConvexSpace.ofConvex (hs : Convex ℝ s) : TopologicalConvexSpace s where
  toConvexSpace := .subtype s (isConvexSet hs)
  continuous_comb := continuous_induced_rng.2 <| by
    simp only [Function.comp_def, coe_comb]
    exact continuous_finsetSum _ fun i _ => ((Δ.continuous_coord i).comp continuous_snd).smul (by fun_prop)

theorem coe_affine_of_convex (hs : Convex ℝ s) (v : Fin (n + 1) → s) (x : Δ n) :
    letI := TopologicalConvexSpace.ofConvex hs
    (affine v x).1 = ∑ i, x i • (v i).1 := coe_comb (isConvexSet hs) v x

end ConvexSets

instance : TopologicalConvexSpace (Δ m) := .ofConvex (convex_stdSimplex ℝ _)

instance : TopologicalConvexSpace I := .ofConvex (convex_Icc 0 1)

instance : TopologicalConvexSpace (Z × Z') where
  continuous_comb {n} := by
    have h := continuous_affine (v := fun (p : (Fin (n + 1) → Z × Z') × Δ n) i => (p.1 i).1) (by fun_prop) continuous_snd
    have h' := continuous_affine (v := fun (p : (Fin (n + 1) → Z × Z') × Δ n) i => (p.1 i).2) (by fun_prop) continuous_snd
    exact (h.prodMk h').congr fun _ => Prod.ext (Prod.fst_iConvexComb ..).symm (Prod.snd_iConvexComb ..).symm

theorem Δ.coe_affine (v : Fin (n + 1) → Δ m) (x : Δ n) (j : Fin (m + 1)) : affine v x j = ∑ i, x i * v i j :=
  (congrFun (coe_affine_of_convex (convex_stdSimplex ℝ _) v x) j).trans (Finset.sum_apply ..)

theorem I.coe_affine (v : Fin (n + 1) → I) (x : Δ n) : (affine v x).1 = ∑ i, x i * v i :=
  coe_affine_of_convex (convex_Icc 0 1) v x

theorem affine_prod (v : Fin (n + 1) → Z × Z') (x : Δ n) :
    affine v x = (affine (fun i => (v i).1) x, affine (fun i => (v i).2) x) :=
  Prod.ext (Prod.fst_iConvexComb _ v) (Prod.snd_iConvexComb _ v)

@[simp] theorem affine_vertex (v : Fin (n + 1) → Z) (i : Fin (n + 1)) : affine v (vertex i) = v i := by
  have : (vertex i).weights = .single i := by ext; simp [Finsupp.single_apply, eq_comm]
  simp [affine, this]

@[simp] theorem affine_const (z : Z) (x : Δ n) : affine (fun _ => z) x = z := iConvexComb_const _ z

theorem affine_comp_affine (v : Fin (m + 1) → Z) (w : Fin (n + 1) → Δ m) :
    (affine v).comp (affine w) = affine fun i => affine v (w i) := ContinuousMap.ext fun x => by
  have : Δ.weights (affine w x) = x.weights.iConvexComb fun i => (w i).weights := by
    ext
    simp [Δ.coe_affine, iConvexComb, Finsupp.sum_mapDomain_index, add_smul, add_mul, Finsupp.sum_fintype]
  exact (congrArg (iConvexComb · v) this).trans (iConvexComb_assoc ..).symm

theorem affine_vertex_eq_id : affine vertex = .id (Δ n) := by ext; simp [Δ.coe_affine]

theorem face_eq_affine (i : Fin (n + 2)) : face i = affine fun j => vertex (i.succAbove j) := by
  ext
  simp [face, Δ.coe_affine, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, eq_comm]

theorem affine_comp_face (v : Fin (n + 2) → Z) (i : Fin (n + 2)) :
    (affine v).comp (face i) = affine fun j => v (i.succAbove j) := by
  simp only [face_eq_affine, affine_comp_affine, affine_vertex]

/-! ## Straight lines -/

/-- The unit interval, as the standard 1-simplex. -/
def I.toSimplex : C(I, Δ 1) := stdSimplexHomeomorphUnitInterval.symm

theorem I.coe_toSimplex (t : I) : ⇑(I.toSimplex t) = ![1 - t.1, t] := rfl

@[simp] theorem I.toSimplex_zero : I.toSimplex 0 = vertex 0 := (Homeomorph.symm_apply_eq _).2 rfl
@[simp] theorem I.toSimplex_one : I.toSimplex 1 = vertex 1 := (Homeomorph.symm_apply_eq _).2 rfl

@[simp] theorem I.toSimplex_affine (x : Δ 1) : I.toSimplex (affine ![0, 1] x) = x :=
  (Homeomorph.symm_apply_eq _).2 (Subtype.ext (show _ = x 1 by simp [I.coe_affine]))

/-- The point (1 − t)p + tq. -/
def lineMap (p q : Z) (t : I) : Z := affine ![p, q] (I.toSimplex t)

@[simp] theorem lineMap_zero (p q : Z) : lineMap p q 0 = p := by simp [lineMap]
@[simp] theorem lineMap_one (p q : Z) : lineMap p q 1 = q := by simp [lineMap]

theorem I.lineMap_eq (a b t : I) : lineMap a b t = convexComb a b t := by ext; simp [lineMap, I.coe_affine, I.coe_toSimplex]

@[simp] theorem affine_pair_self (p : Z) (x : Δ 1) : affine ![p, p] x = p := by
  rw [show ![p, p] = fun _ => p from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), affine_const]

@[simp] theorem lineMap_self (p : Z) (t : I) : lineMap p p t = p := affine_pair_self p _

@[fun_prop] theorem continuous_lineMap {p q : X → Z} {t : X → I} (hp : Continuous p) (hq : Continuous q)
    (ht : Continuous t) : Continuous fun x => lineMap (p x) (q x) (t x) := continuous_affine (by fun_prop) (by fun_prop)

instance (priority := low) [Nonempty Z] : ContractibleSpace Z :=
  have z : Z := Classical.arbitrary Z
  (contractible_iff_id_nullhomotopic Z).2 ⟨z, ⟨{ toFun q := lineMap q.2 z q.1 }, by simp, by simp⟩⟩

/-- Short edges stay in a given neighbourhood. -/
theorem eventually_affine_mem {z : Z} {V : Set Z} (hV : V ∈ 𝓝 z) : ∀ᶠ w in 𝓝 z, ∀ x, affine ![z, w] x ∈ V := by
  have hc : Continuous fun p : Z × Δ 1 => affine ![z, p.1] p.2 := continuous_affine (by fun_prop) continuous_snd
  exact (isCompact_univ.eventually_forall_of_forall_eventually (P := fun w x => affine ![z, w] x ∈ V)
    fun x _ => hc.tendsto' (z, x) z (affine_pair_self z x) hV).mono fun _ h x => h x trivial

instance (priority := low) : LocallyPathConnectedSpace Z :=
  locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.2 fun z _ hV hz =>
    (eventually_affine_mem (hV.mem_nhds hz)).mono fun w h =>
      ⟨⟨{ toFun t := lineMap z w t }, lineMap_zero z w, lineMap_one z w⟩, fun t => h (I.toSimplex t)⟩

/-! ## The two halves of a concatenation -/

/-- The midpoint of the unit interval. -/
def I.half : I := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp] theorem I.coe_half : (I.half : ℝ) = 1 / 2 := rfl

theorem trans_first_half {x y z : X} (γ : Path x y) (δ : Path y z) (s : I) : γ.trans δ (convexComb 0 I.half s) = γ s := by
  have : (convexComb 0 I.half s).1 = s / 2 := by simp; ring
  rw [← Path.extend_extends', this, Path.extend_trans_of_le_half _ _ (by linarith [s.2.2]), ← γ.extend_extends']
  congr 1; ring

theorem trans_second_half {x y z : X} (γ : Path x y) (δ : Path y z) (s : I) : γ.trans δ (convexComb I.half 1 s) = δ s := by
  have : (convexComb I.half 1 s).1 = (s + 1) / 2 := by simp; ring
  rw [← Path.extend_extends', this, Path.extend_trans_of_half_le _ _ (by linarith [s.2.1]), ← δ.extend_extends']
  congr 1; ring

/-! ## Edges and triangles -/

/-- The image under `f` of the straight edge from `p` to `q`. -/
def edge (f : C(Z, X)) (p q : Z) : C(Δ 1, X) := f.comp (affine ![p, q])

/-- The image under `f` of the flat triangle with vertices `p`, `q`, `r`. -/
def triangle (f : C(Z, X)) (p q r : Z) : C(Δ 2, X) := f.comp (affine ![p, q, r])

/-- A path, as a singular 1-simplex. -/
def _root_.Path.toEdge {x y : X} (γ : Path x y) : C(Δ 1, X) := edge γ.toContinuousMap 0 1

variable (f : C(Z, X)) (p q r : Z)

@[simp] theorem edge_vertex_zero : edge f p q (vertex 0) = f p := by simp [edge]
@[simp] theorem edge_vertex_one : edge f p q (vertex 1) = f q := by simp [edge]

theorem comp_edge (g : C(X, Y)) : g.comp (edge f p q) = edge (g.comp f) p q := rfl

private theorem triangle_face (i : Fin 3) :
    (triangle f p q r).comp (face i) = edge f (![p, q, r] (i.succAbove 0)) (![p, q, r] (i.succAbove 1)) := by
  rw [triangle, ContinuousMap.comp_assoc, affine_comp_face]
  exact congrArg (fun v => f.comp (affine v)) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

@[simp] theorem triangle_face_zero : (triangle f p q r).comp (face 0) = edge f q r := triangle_face f p q r 0
@[simp] theorem triangle_face_one : (triangle f p q r).comp (face 1) = edge f p r := triangle_face f p q r 1
@[simp] theorem triangle_face_two : (triangle f p q r).comp (face 2) = edge f p q := triangle_face f p q r 2

@[simp] theorem affine_pair_prod (p q : Z × Z') (x : Δ 1) :
    affine ![p, q] x = (affine ![p.1, q.1] x, affine ![p.2, q.2] x) := by
  rw [affine_prod]
  congr 3 <;> exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

end RelationGap
