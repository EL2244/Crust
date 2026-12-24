import KeysThatCompose.Derivations.Triples

/-!
# The rule of the commutator (Lemma 7.2)

From "a symmetry lies in `U t`" and "a symmetry lies in `V c`" infer "a symmetry lies in `W c⁻¹ t c t⁻¹`". This takes
three rounds. The first reads both premises as literals about triples and chains them. The second turns the triple into
a pair, and the third is the same unpairing that ends a conjugation.
-/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity
open Subgroup (normalizer)
open scoped commutatorElement

variable {G X S : Type} [Group G] [MulAction G X] {x : X}

/-- Three points as a triple. -/
def triple (x y z : X) : Triple X := ![x, y, z]

theorem triple_smul_triple (g h k : G) (x y z : X) : triple g h k • triple x y z = triple (g • x) (h • y) (k • z) :=
  (FinVec.etaExpand_eq _).symm

theorem triple_smul_thrice (g h k : G) (x : X) : triple g h k • thrice x = triple (g • x) (h • x) (k • x) :=
  (FinVec.etaExpand_eq _).symm

/-- The masks `(u, v, k * u * v)`, for `u` from `U`, `v` from `V` and `k` from `W`. -/
def tripledMask (U V W : Law G) : Law (Triple G) :=
  U.bind fun u => V.bind fun v => W.map fun k => triple u v (k * u * v)

/-- The literal after the first round. -/
def Literal.tripled (U V W : Law G) (t c : G) : Literal (Triple G) :=
  ⟨tripledMask U V W, fun b => if b = 0 then triple t 1 t else triple 1 c (t * c * t⁻¹)⟩

def Inference.tripleUp (x : X) (U V W : Law G) (t c : G) : Inference (Triple G) (Triple X) (Option S) :=
  .single 0 (tripledMask U V W) (fun _ q => triple (t • x) (q 1 0) (t • q 1 0))
    (fun p _ => triple (p 1 0) (c • x) ((t * c * t⁻¹) • p 1 0)) fun _ => 1

def Inference.untriple (x : X) (V W : Law G) : Inference (Triple G) (Triple X) (Option S) :=
  .single 0 (pairedMask V W) (fun _ q => couple x (q 0 0)) (fun _ q => couple (q 0 1) (q 0 2)) fun h => couple 1 (h 0)⁻¹

/-- The subgroups `U` and `V` normalize `W`, and commute modulo `W`. -/
structure CommuteModulo (U V W : Subgroup G) : Prop where
  left : U ≤ normalizer W
  right : V ≤ normalizer W
  commute : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ W

variable {U V W : Subgroup G} {t c : G}

theorem conj_mem_of_normalizer {g k : G} (hg : g ∈ normalizer W) (hk : k ∈ W) : g * k * g⁻¹ ∈ W :=
  (Subgroup.mem_normalizer_iff.1 hg k).1 hk

/-- What commutes with `t` and `c` modulo `W` also commutes with `t * c * t⁻¹`. -/
theorem commutator_conj_mem {u : G} (ht : t ∈ normalizer W) (hc : c ∈ normalizer W) (hut : ⁅u, t⁆ ∈ W)
    (huc : ⁅u, c⁆ ∈ W) : ⁅u, t * c * t⁻¹⁆ ∈ W := by
  simpa [commutatorElement_def, mul_assoc] using W.mul_mem (W.mul_mem hut (conj_mem_of_normalizer ht huc))
    (conj_mem_of_normalizer (mul_mem (mul_mem ht hc) (inv_mem ht)) (W.inv_mem hut))

variable [Finite G]

theorem mem_support_tripledMask {g : Triple G} :
    g ∈ (tripledMask (uniformIn U) (uniformIn V) (uniformIn W)).support ↔
      ∃ u ∈ U, ∃ v ∈ V, ∃ k ∈ W, triple u v (k * u * v) = g := by
  simp [tripledMask]

theorem isMask_tripledMask (h : CommuteModulo U V W) :
    IsMask (tripledMask (uniformIn U) (uniformIn V) (uniformIn W)) := by
  intro g hg
  obtain ⟨u₀, hu₀, v₀, hv₀, k₀, hk₀, rfl⟩ := mem_support_tripledMask.1 hg
  conv_rhs => rw [tripledMask, ← isMask_uniformIn U u₀ (by simpa), Law.map_bind]
  rw [tripledMask, Law.bind_map]
  refine Law.bind_congr_support _ fun u hu => ?_
  conv_rhs => rw [← isMask_uniformIn V v₀ (by simpa), Law.map_bind]
  rw [Law.bind_map]
  refine Law.bind_congr_support _ fun v hv => ?_
  rw [mem_support_uniformIn] at hu hv
  have rest := conj_mem_of_normalizer (h.left hu)
    (W.mul_mem (conj_mem_of_normalizer (h.right hv) hk₀) (W.inv_mem (h.commute u₀ hu₀ v hv)))
  conv_rhs => rw [← isMask_uniformIn W _ (mem_support_uniformIn.2 rest), Law.map_map]
  rw [Law.map_map]
  exact (uniformIn W).map_congr fun k =>
    (triple_smul_triple u v (k * u * v) u₀ v₀ (k₀ * u₀ * v₀)).trans (by simp [commutatorElement_def, mul_assoc])

theorem Inference.valid_tripleUp (h : CommuteModulo U V W) (ht : ∀ v ∈ V, ⁅v, t⁆ ∈ W)
    (hd : ∀ u ∈ U, ⁅u, t * c * t⁻¹⁆ ∈ W) :
    (tripleUp (S := S) x (uniformIn U) (uniformIn V) (uniformIn W) t c).Valid (thrice x) (Literal.of U 1 t).lift
      (Literal.of V 1 c).lift fun _ => .tripled (uniformIn U) (uniformIn V) (uniformIn W) t c := by
  have first {y z : X} (copy : Masked (uniformIn V) y z) :
      Masked (tripledMask (uniformIn U) (uniformIn V) (uniformIn W)) (triple (t • x) y (t • y))
        (triple (t • x) z (t • z)) := by
    obtain ⟨v, hv, rfl⟩ := copy
    rw [mem_support_uniformIn] at hv
    exact ⟨_, mem_support_tripledMask.2 ⟨1, U.one_mem, v, hv, _, W.inv_mem (ht v hv), rfl⟩,
      by simp [triple_smul_triple, commutatorElement_def, mul_smul]⟩
  have second {y z : X} (copy : Masked (uniformIn U) y z) :
      Masked (tripledMask (uniformIn U) (uniformIn V) (uniformIn W)) (triple y (c • x) ((t * c * t⁻¹) • y))
        (triple z (c • x) ((t * c * t⁻¹) • z)) := by
    obtain ⟨u, hu, rfl⟩ := copy
    rw [mem_support_uniformIn] at hu
    exact ⟨_, mem_support_tripledMask.2 ⟨u, hu, 1, V.one_mem, _, W.inv_mem (hd u hu), rfl⟩,
      by simp [triple_smul_triple, commutatorElement_def, mul_smul]⟩
  refine valid_through (R := .tripled (uniformIn U) (uniformIn V) (uniformIn W) t c) (isMask_tripledMask h)
    (triple (t • x) (c • x) (t • c • x)) (fun p q hp hq => ⟨first (hq.of_lift 1), ?_⟩) fun p q hp hq => ⟨?_, ?_⟩
  · simpa [Literal.tripled, mul_smul] using second (y := t • x) (hp.of_lift 1)
  · simpa [Literal.HasType, Literal.tripled, triple_smul_thrice] using first (y := (1 : G) • x) (hq.of_lift 1)
  · simpa [Literal.HasType, Literal.tripled, triple_smul_thrice] using second (y := (1 : G) • x) (hp.of_lift 1)

theorem Inference.valid_untriple (h : CommuteModulo U V W) (t c : G) {P : Literal (Triple G)} :
    (untriple (S := S) x (uniformIn V) (uniformIn W)).Valid (thrice x) P
      (.tripled (uniformIn U) (uniformIn V) (uniformIn W) t c)
      fun _ => .paired (uniformIn V) (uniformIn W) c (t * c * t⁻¹) := by
  refine valid_single (isMask_pairedMask h.right) (fun _ q _ hq => ?_) fun _ q _ _ g hg eq g' hg' => ?_
  · obtain ⟨g, hg, eq⟩ := hq 0
    obtain ⟨u, hu, v, hv, k, hk, rfl⟩ := mem_support_tripledMask.1 hg
    exact ⟨_, mem_support_pairedMask.2 ⟨v, hv, _, W.mul_mem hk (h.commute u hu v hv), rfl⟩,
      by simp [eq, Literal.tripled, couple_smul_couple, triple, thrice, commutatorElement_def, mul_smul]⟩
  · obtain ⟨u, hu, v, hv, k, hk, rfl⟩ := mem_support_tripledMask.1 hg
    obtain ⟨v', hv', k', hk', rfl⟩ := mem_support_pairedMask.1 hg'
    -- Bob undoes his own `u` in the second place, which passes through Alice's `v'` modulo `W`.
    have passed {g : G} (mem : g ∈ W) :=
      W.mul_mem (conj_mem_of_normalizer (h.left (U.inv_mem hu)) mem) (h.commute _ (U.inv_mem hu) v' hv')
    refine ⟨⟨_, mem_support_pairedMask.2 ⟨v', hv', _, passed hk', rfl⟩, ?_⟩,
      ⟨_, mem_support_pairedMask.2 ⟨v' * v, V.mul_mem hv' hv, _,
        passed (W.mul_mem hk' (conj_mem_of_normalizer (h.right hv') hk)), rfl⟩, ?_⟩⟩ <;>
    simp [eq, Literal.tripled, Literal.paired, couple_smul_couple, couple_smul_thrice, triple_smul_thrice, triple,
      thrice, commutatorElement_def, mul_smul]

end KeysThatCompose.Derivations
