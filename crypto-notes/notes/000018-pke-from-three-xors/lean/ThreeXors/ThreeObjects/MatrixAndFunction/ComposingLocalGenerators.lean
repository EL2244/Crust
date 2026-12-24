import ThreeXors.ThinTables.Tables.CriterionForBlindness
import ThreeXors.ThreeObjects.MatrixAndFunction.LocalAndComposedGenerators

/-! # Composing a local generator with itself

The steps "Composition" and "Advantage 1/4" in the proof of Theorem 17.2. An output of the composition is computed by a
tree of predicates, whose leaves look up bits of the seed. The function index lists the truth tables of the predicates,
and Φ evaluates the tree.

One more generator multiplies the number of lookups by a constant, adds a constant to the depth, and adds its advantage
(`compose_with_generator`). The step is repeated in `compose_repeatedly`. Every 2d steps double the logarithm of the
length, until it reaches the target (`lenAt_double`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.LocalGenerators
open Filter Finset Pke.Split

/-! ## Composed generators on any index types -/

/-- A composed generator from 2^b to 2^n bits, in the form that suits the induction. It is `HasComposedGenerator` with
any finite types for the bits of the public index (W), the pointers (κ) and the bits of a function index (Λ). The one
number X bounds the last two and the width of Φ. As there, D is the depth of Φ, c is the size of the circuit for the
pointers and function indices, and (s, ε) is the security. -/
def RowT (X D b n s c : ℕ) (ε : ℝ) : Prop :=
  ∃ (W κ Λ : Type) (_ : Fintype W) (_ : Fintype κ) (_ : Fintype Λ)
    (ptr : (W → F2) → V n → κ → V b) (lab : (W → F2) → V n → Λ → F2) (Φ : (Λ → F2) → (κ → F2) → F2),
    Fintype.card κ ≤ X ∧ Fintype.card Λ ≤ X ∧ HasTower (fun z : (Λ → F2) × (κ → F2) => Φ z.1 z.2) D X ∧
    HasCirc (fun w => (fun x a => indicatorVec (ptr w x a), lab w)) c ∧
    Pseudorandom s ε fun ω : (W → F2) × (V b → F2) => (ω.1, fun x => Φ (lab ω.1 x) fun a => ω.2 (ptr ω.1 x a))

/-- The empty composition is the identity: output x looks up bit x of the seed. -/
theorem compose_no_generators (b s : ℕ) : RowT 1 0 b b s 0 0 := by
  refine ⟨Empty, Unit, Empty, inferInstance, inferInstance, inferInstance, fun _ x _ => x, fun _ _ e => e.elim,
    fun _ z => z (),
    by simp, by simp, IsAffine.hasTower (by fun_prop), (IsProj.const _).hasCirc, .of_law_eq law_id⟩

/-- The depth, the size of the circuit for the pointers and function indices, and the advantage can be increased. -/
theorem RowT.mono {X D b n s c D' c' : ℕ} {ε ε' : ℝ} (h : RowT X D b n s c ε)
    (hD : D ≤ D') (hc : c ≤ c') (he : ε ≤ ε') : RowT X D' b n s c' ε' :=
  let ⟨W, κ, Λ, iW, iκ, iΛ, ptr, lab, Φ, lookups, index, depth, hH, secure⟩ := h
  ⟨W, κ, Λ, iW, iκ, iΛ, ptr, lab, Φ, lookups, index, depth.mono hD le_rfl, hH.mono hc, secure.mono le_rfl he⟩

/-- Numbering the pointers and the bits of the public index and of a function index gives a composed generator on
strings. -/
theorem RowT.hasComposedGenerator {X D b n s c S : ℕ} {ε : ℝ} (h : RowT X D b n s c ε) (hS : X ≤ S) :
    ∃ K La p, K ≤ X ∧ La ≤ X ∧ HasComposedGenerator K La D S b n p s c ε := by
  obtain ⟨W, κ, Λ, _, _, _, ptr, lab, Φ, lookups, index, depth, hH, secure⟩ := h
  let eW := Fintype.equivFin W
  let eK := Fintype.equivFin κ
  let eL := Fintype.equivFin Λ
  refine ⟨_, _, Fintype.card W, lookups, index, fun w x a => ptr (fun t => w (eW t)) x (eK.symm a),
    fun w x a => lab (fun t => w (eW t)) x (eL.symm a), fun y z => Φ (fun t => y (eL t)) fun t => z (eK t), ?_, ?_, ?_⟩
  · exact (depth.comp_affine (f := fun z : V _ × V _ => (fun t => z.1 (eL t), fun t => z.2 (eK t)))
      (by fun_prop)).mono le_rfl hS
  · have output : IsProj fun H : (V n → κ → V b → F2) × (V n → Λ → F2) =>
        (fun x a => H.1 x (eK.symm a), fun x a => H.2 x (eL.symm a)) := by fun_prop
    exact output.comp_circ (hH.comp_proj (f := fun (w : V _) t => w (eW t)) (by fun_prop))
  · have numbered := (secure.comp_key (law_pair_unif (law_restrict eW.injective) fun _ => law_id)).map_proj
      (f := fun q : (W → F2) × (V n → F2) => (fun i => q.1 (eW.symm i), q.2)) (by fun_prop)
      (law_pair_unif (law_restrict eW.symm.injective) fun _ => law_id)
    simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using numbered

/-! ## One more local generator -/

/-- A local generator remains one when outputs are dropped and the bounds are weakened. -/
theorem HasLocalGenerator.mono {k u m m' p s s' c c' : ℕ} {ε ε' : ℝ} (h : HasLocalGenerator k u m p s c ε)
    (hm : m' ≤ m) (hs : s' ≤ s) (hc : c ≤ c') (he : ε ≤ ε') : HasLocalGenerator k u m' p s' c' ε' := by
  obtain ⟨place, pred, indexMap, secure⟩ := h
  obtain ⟨e, injective⟩ : ∃ e : V m' → V m, e.Injective := ⟨_, Function.extend_injective (Fin.castLE_injective hm) 0⟩
  have drop : IsProj fun q : (V m → Fin k → V u → F2) × (V m → V k → F2) =>
      (fun i => q.1 (e i), fun i => q.2 (e i)) := by fun_prop
  have dropped := secure.map_proj (f := fun q : V p × (V m → F2) => (q.1, fun i => q.2 (e i))) (by fun_prop)
    (law_pair_unif law_id fun _ => law_restrict injective)
  exact ⟨fun w i => place w (e i), fun w i => pred w (e i), (drop.comp_circ indexMap).mono hc, dropped.mono hs he⟩

/-- A node of the tree takes the truth table of a predicate on k bits and its k arguments, and returns the value. This
has a depth and a width that depend only on k. -/
theorem hasTower_eval_truth_table (k : ℕ) : ∃ D S, HasTower (fun q : (V k → F2) × V k => q.1 q.2) D S := by
  -- Add up the entries of the table, each times the indicator that the arguments point to it.
  have program : HasProg (fun q : (V k → F2) × V k => ∑ a : V k, q.1 a * ∏ j, (q.2 j + a j + 1)) _ :=
    HasProg.sum_const univ fun a _ => (IsAffine.hasProg (by fun_prop)).mul <| HasProg.prod_const univ fun j _ =>
      IsAffine.hasProg (f := fun q : (V k → F2) × V k => q.2 j + a j + 1) (by fun_prop)
  exact ⟨_, _, Pke.Split.HasProg.hasTower (program.congr fun q => by simp [F2.prod_add_add_one]) Nat.lt_two_pow_self.le⟩

namespace ComposedMap
variable {W κ Λ : Type} {k b u m p s c c' D D₀ S₀ X : ℕ} {ε ε' : ℝ}
  (G : ComposedMap W κ Λ b u) (place : V p → V m → Fin k → V u) (pred : V p → V m → V k → F2)

/-- G followed by the k-local map with the positions `place` and the predicates `pred`. A new output has the pointers of
the k old outputs that it reads, and its function index consists of its own truth table and of their indices. -/
def andThenLocal : ComposedMap (W ⊕ Fin p) (Fin k × κ) (V k ⊕ Fin k × Λ) b m where
  ptr w x a := G.ptr (fun t => w (.inl t)) (place (fun t => w (.inr t)) x a.1) a.2
  lab w x := Sum.elim (pred (fun t => w (.inr t)) x)
    fun a => G.lab (fun t => w (.inl t)) (place (fun t => w (.inr t)) x a.1) a.2
  Φ y z := y (.inl fun j => G.Φ (fun l => y (.inr (j, l))) fun a => z (j, a))

/-- The new Φ puts one node of depth D₀ and width S₀ on top of k copies of the old one. -/
theorem hasTower_andThenLocal [Fintype κ] [Fintype Λ] (node : HasTower (fun q : (V k → F2) × V k => q.1 q.2) D₀ S₀)
    (depth : HasTower (fun z : (Λ → F2) × (κ → F2) => G.Φ z.1 z.2) D X) (hX : 1 ≤ X) :
    HasTower (fun z : _ × _ => (G.andThenLocal place pred).Φ z.1 z.2) (D + 1 + D₀) ((2 ^ k + k) * X + S₀) := by
  have table : HasTowers (fun (z : (V k ⊕ Fin k × Λ → F2) × (Fin k × κ → F2)) a => z.1 (.inl a)) D X :=
    IsAffine.hasTowers (by fun_prop) hX
  have subtrees : HasTowers (fun (z : (V k ⊕ Fin k × Λ → F2) × (Fin k × κ → F2)) j =>
      G.Φ (fun l => z.1 (.inr (j, l))) fun a => z.2 (j, a)) D X := fun j =>
    depth.comp_affine (f := fun z : (V k ⊕ Fin k × Λ → F2) × (Fin k × κ → F2) =>
      (fun l => z.1 (.inr (j.1, l)), fun a => z.2 (j.1, a))) (by fun_prop)
  exact (node.subst (table.prodMk subtrees)).mono le_rfl (by simp)

/-- A bit of a new pointer or function index is a bit of a new truth table, or the inner product of the indicator vector
of a position with 2^u old bits. -/
theorem hasCirc_andThenLocal [Fintype W] [Fintype κ] [Fintype Λ] (hH : HasCirc G.pointersAndIndices c)
    (indexMap : HasCirc (fun w => (fun i j => indicatorVec (place w i j), pred w)) c') :
    HasCirc (G.andThenLocal place pred).pointersAndIndices
      (c + c' + 2 ^ m * (k * Fintype.card κ * 2 ^ b + k * Fintype.card Λ) * (2 ^ u * 2)) := by
  let Both := ((V u → κ → V b → F2) × (V u → Λ → F2)) × (V m → Fin k → V u → F2) × (V m → V k → F2)
  have both := (hH.comp_proj (f := fun (w : W ⊕ Fin p → F2) t => w (.inl t)) (by fun_prop)).prodMk
    (indexMap.comp_proj (f := fun (w : W ⊕ Fin p → F2) t => w (.inr t)) (by fun_prop))
  have inner {f g : V u → Both → F2} (hf : ∀ i, IsProj (f i)) (hg : ∀ i, IsProj (g i)) :
      HasCirc (fun z => ∑ i, f i z * g i z) (2 ^ u * 2) :=
    (HasCirc.sum univ (s := 1) fun i _ => IsProj.op (· * ·) (hf i) (hg i)).mono (by simp)
  have pointers : HasCirc (fun (z : Both) x (a : Fin k × κ) β => ∑ i, z.2.1 x a.1 i * z.1.1 i a.2 β) _ :=
    .pi_const fun x => .pi_const fun a => .pi_const fun β => inner (fun i => by fun_prop) fun i => by fun_prop
  have subtrees : HasCirc (fun (z : Both) x (a : Fin k × Λ) => ∑ i, z.2.1 x a.1 i * z.1.2 i a.2) _ :=
    .pi_const fun x => .pi_const fun a => inner (fun i => by fun_prop) fun i => by fun_prop
  have indices := IsProj.comp_circ (g := fun (q : Both × (V m → Fin k × Λ → F2)) x => Sum.elim (q.1.2.2 x) (q.2 x))
    (by unfold Both; fun_prop) ((IsProj.id.hasCirc (s := 0)).prodMk subtrees)
  refine (((pointers.prodMk indices).comp both).congr fun w => ?_).mono (le_of_eq ?_)
  · simp only [inner_indicatorVec]
    rfl
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring

/-- The advantages add. First replace the output of G by a uniform string, and then use the local generator. -/
theorem andThenLocal_pseudorandom [Fintype W] {s' : ℕ} (hs : s + 2 ^ m * (2 ^ k * (k + 2)) ≤ s')
    (inner : Pseudorandom s' ε fun ω : (W → F2) × (V b → F2) => (ω.1, G.outputBits ω.1 ω.2))
    (outer : Pseudorandom s ε' fun ω : V p × (V u → F2) => (ω.1, fun i => pred ω.1 i fun j => ω.2 (place ω.1 i j))) :
    Pseudorandom s (ε + ε') fun ω : (W ⊕ Fin p → F2) × (V b → F2) =>
      (ω.1, (G.andThenLocal place pred).outputBits ω.1 ω.2) := by
  let last (ξ : V p) (q : (W → F2) × (V u → F2)) : (W ⊕ Fin p → F2) × (V m → F2) :=
    (Sum.elim q.1 ξ, fun i => pred ξ i fun j => q.2 (place ξ i j))
  have last_circ (ξ : V p) : HasCirc (last ξ) (2 ^ m * (2 ^ k * (k + 2))) := by
    have index : HasCirc (fun q : (W → F2) × (V u → F2) => Sum.elim q.1 ξ) 0 := IsProj.hasCirc (by fun_prop)
    have both := index.prodMk (HasCirc.pi_const fun i : V m => (HasCirc.table (pred ξ i)).comp_proj
      (f := fun (q : (W → F2) × (V u → F2)) j => q.2 (place ξ i j)) (by fun_prop))
    refine both.mono ?_
    simp only [len_fun, len_F2, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_one, zero_add, le_rfl]
  -- In the first step the new public index ξ is fixed, and in the second the old one.
  have first := Indist.law_prod (Ξ := V p) (s := s)
    (X := fun q : V p × (W → F2) × (V b → F2) => last q.1 (q.2.1, G.outputBits q.2.1 q.2.2))
    (Y := fun q : V p × (W → F2) × (V u → F2) => last q.1 q.2) fun ξ => inner.coins_circ (X := last ξ) (last_circ ξ) hs
  have halves (w : W ⊕ Fin p → F2) : (Sum.elim (fun t => w (.inl t)) fun t => w (.inr t)) = w :=
    Sum.elim_comp_inl_inr w
  let join (w : W → F2) (a : V p × (V m → F2)) : (W ⊕ Fin p → F2) × (V m → F2) := (Sum.elim w a.1, a.2)
  have joined : (law fun q : (W → F2) × V p × (V m → F2) => join q.1 q.2) = unif _ :=
    law_bijective (Function.bijective_iff_has_inverse.2
      ⟨fun q => (fun t => q.1 (.inl t), fun t => q.1 (.inr t), q.2), fun _ => rfl, fun q => Prod.ext (halves _) rfl⟩)
  have outer' : (law fun ω : V p × (V u → F2) => (ω.1, fun i => pred ω.1 i fun j => ω.2 (place ω.1 i j))) ≈[s, ε']
      law fun a : V p × (V m → F2) => a := outer
  have second := outer'.shift_advice (Φ := join) fun w => by fun_prop
  rw [joined] at second
  rw [law_left_comm fun q : V p × (W → F2) × (V u → F2) => last q.1 q.2] at first
  have both : Pseudorandom s (ε + ε') fun q : V p × (W → F2) × (V b → F2) =>
      last q.1 (q.2.1, G.outputBits q.2.1 q.2.2) := Indist.trans first second
  -- The public index of the composition consists of the two public indices.
  have split : (law fun q : (W ⊕ Fin p → F2) × (V b → F2) => (fun t => q.1 (.inr t), fun t => q.1 (.inl t), q.2)) =
      unif _ :=
    law_bijective (Function.bijective_iff_has_inverse.2
      ⟨fun q => (Sum.elim q.2.1 q.1, q.2.2), fun q => Prod.ext (halves _) rfl, fun _ => rfl⟩)
  have result := both.comp_key split
  simp only [last, halves, outputBits] at result
  unfold outputBits
  simp only [andThenLocal, Sum.elim_inl, Sum.elim_inr]
  exact result

end ComposedMap

/-- Applying a k-local generator to the output of a composed one gives a composed one. The numbers D₀ and S₀ are the
depth and width of one node, and 2^N bounds all lengths. -/
theorem compose_with_generator {k B D₀ S₀ X D b u m N p s c c' : ℕ} {ε ε' : ℝ}
    (node : HasTower (fun q : (V k → F2) × V k => q.1 q.2) D₀ S₀) (hB : 2 ^ k + k + S₀ + 2 ≤ B) (hX : 1 ≤ X)
    (hb : b ≤ N) (hu : u ≤ N) (hm : m ≤ N)
    (composed : RowT X D b u (s + 2 ^ N * B ^ 2) c ε) (generator : HasLocalGenerator k u m p s c' ε') :
    RowT (B * X) (D + 1 + D₀) b m s (c + c' + B * X * 2 ^ (3 * N + 2)) (ε + ε') := by
  obtain ⟨W, κ, Λ, _, _, _, ptr, lab, Φ, lookups, index, depth, hH, inner⟩ := composed
  obtain ⟨place, pred, indexMap, outer⟩ := generator
  let G : ComposedMap W κ Λ b u := ⟨ptr, lab, Φ⟩
  let G' := G.andThenLocal place pred
  have pos := Nat.two_pow_pos k
  have width : (2 ^ k + k) * X + S₀ ≤ B * X := by nlinarith
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, G'.ptr, G'.lab, G'.Φ, ?_, ?_,
    (G.hasTower_andThenLocal place pred node depth hX).mono le_rfl width,
    (G.hasCirc_andThenLocal place pred hH indexMap).mono (Nat.add_le_add_left ?_ _),
    G.andThenLocal_pseudorandom place pred (by rw [sq]; gcongr <;> omega) inner outer⟩
  · simpa using Nat.mul_le_mul (by omega) lookups
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    nlinarith
  · calc _ ≤ 2 ^ N * (B * X * 2 ^ N + B * X) * (2 ^ N * 2) := by gcongr <;> omega
      _ ≤ 2 ^ N * (B * X * 2 ^ N + B * X * 2 ^ N) * (2 ^ N * 2) := by
          gcongr _ * (_ + ?_) * _
          exact Nat.le_mul_of_pos_right _ N.two_pow_pos
      _ = B * X * 2 ^ (3 * N + 2) := by ring

/-! ## The lengths -/

/-- The logarithm u_r of the length after r steps. It starts at b, and a step takes u to u + u/d, but not beyond the
target N. -/
def lenAt (d N b : ℕ) : ℕ → ℕ
  | 0 => b
  | r + 1 => min (lenAt d N b r + lenAt d N b r / d) N

/-- The length never exceeds the target. -/
theorem lenAt_le {d N b : ℕ} (hb : b ≤ N) : ∀ r, lenAt d N b r ≤ N
  | 0 => hb
  | _ + 1 => min_le_right _ _

/-- Each of j further steps adds at least u_r/d to the logarithm of the length, until it reaches the target. -/
theorem lenAt_add {d N b : ℕ} (hb : b ≤ N) (r : ℕ) :
    ∀ j, min (lenAt d N b r + j * (lenAt d N b r / d)) N ≤ lenAt d N b (r + j)
  | 0 => by simp
  | j + 1 => by
    have ih := lenAt_add (d := d) hb r j
    have top := lenAt_le (d := d) hb r
    have up : lenAt d N b r ≤ lenAt d N b (r + j) := le_trans (le_min (Nat.le_add_right _ _) top) ih
    have := Nat.div_le_div_right (c := d) up
    change _ ≤ min (lenAt d N b (r + j) + lenAt d N b (r + j) / d) N
    rw [add_mul, one_mul]
    generalize lenAt d N b (r + j) / d = y at *
    generalize lenAt d N b r / d = x at *
    generalize j * x = z at *
    omega

/-- The length never falls below that of the seed. -/
theorem le_lenAt {d N b : ℕ} (hb : b ≤ N) (r : ℕ) : b ≤ lenAt d N b r := by
  have := lenAt_add (d := d) hb 0 r
  rw [zero_add] at this
  exact le_trans (le_min (Nat.le_add_right _ _) hb) this

/-- Every 2d steps double the logarithm of the length, until it reaches the target. -/
theorem lenAt_double {d N b : ℕ} (hd : 0 < d) (hb : b ≤ N) (h2 : 2 * d ≤ b) :
    ∀ e, min (2 ^ e * b) N ≤ lenAt d N b (2 * d * e)
  | 0 => by simp [lenAt]
  | e + 1 => by
    have ih := lenAt_double hd hb h2 e
    have st := lenAt_add (d := d) hb (2 * d * e) (2 * d)
    have lo := le_lenAt (d := d) hb (2 * d * e)
    rw [mul_add, mul_one, pow_succ]
    generalize lenAt d N b (2 * d * e + 2 * d) = y at *
    generalize lenAt d N b (2 * d * e) = x at *
    have := Nat.lt_mul_div_succ x hd
    rw [mul_add, mul_one] at this
    rw [mul_assoc 2 d] at st
    rw [mul_right_comm]
    generalize d * (x / d) = z at *
    generalize 2 ^ e * b = t at *
    omega

/-! ## Many local generators -/

/-- The composition of r local generators of stretch 1 + 1/d has at most B^r lookups, depth r(D₀ + 1) and advantage
rε. -/
theorem compose_repeatedly {k d B D₀ S₀ b N s₀ c₀ : ℕ} {ε : ℝ}
    (node : HasTower (fun q : (V k → F2) × V k => q.1 q.2) D₀ S₀) (hB : 2 ^ k + k + S₀ + 2 ≤ B) (hb : b ≤ N)
    (generators : ∀ u, b ≤ u → u ≤ N → ∃ p, HasLocalGenerator k u (u + u / d) p s₀ c₀ ε)
    (r s : ℕ) (hs : s + r * (2 ^ N * B ^ 2) ≤ s₀) :
    RowT (B ^ r) (r * (D₀ + 1)) b (lenAt d N b r) s (r * (c₀ + B ^ r * 2 ^ (3 * N + 2))) (r * ε) := by
  have pos : 0 < B := lt_of_lt_of_le (Nat.succ_pos _) hB
  induction r generalizing s with
  | zero => simpa [lenAt] using compose_no_generators b s
  | succ r ih =>
    rw [add_one_mul] at hs
    obtain ⟨p, generator⟩ := generators _ (le_lenAt hb r) (lenAt_le hb r)
    have composed := compose_with_generator node hB (Nat.pow_pos pos) hb (lenAt_le hb r) (lenAt_le hb (r + 1))
      (ih (s + 2 ^ N * B ^ 2) (by omega))
      (generator.mono (m' := lenAt d N b (r + 1)) (min_le_left _ _) (by omega) le_rfl le_rfl)
    rw [← pow_succ'] at composed
    refine composed.mono (by rw [add_one_mul]; omega) ?_ (by push_cast; linarith)
    rw [add_one_mul, add_assoc]
    gcongr
    omega

end Pke.LocalGenerators
