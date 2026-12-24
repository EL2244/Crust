import GraphIsomorphism.Groups.CompositionFactors
import GraphIsomorphism.Main

/-!
# Tests of the statements

A hypothesis that had been written down wrongly could be false, and the results would then say nothing. Here are two
ways in which that could have happened to the hypotheses on primitive groups, and has not. Their bounds do not fail in
some degenerate degree, and the large primitive groups do count as Cameron groups. Moreover, `Cameron` follows from
Maróti's theorem in its printed form.

We also give examples that meet and that fail the definitions, check that `ReducibleProblems` covers the usual many-one
reductions, and spell out the time bounds for graphs. That `InGamma` is the usual class is proved in
`Groups/CompositionFactors`.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv

/-- The bounds on the order in `Cameron` and `GroheNeuenSchweitzer` hold, with a suitable constant, up to any given
degree. -/
theorem order_bounds_in_small_degree (M : ℕ) : ∃ c, ∀ d, 2 ≤ d → ∀ (Ω : Type) [Finite Ω] [Nontrivial Ω]
    (P : Subgroup (Perm Ω)), Nat.card Ω ≤ M → Nat.card P ≤ Nat.card Ω ^ (c * Nat.log 2 d) :=
  ⟨M, fun _ two _ _ _ P le => (card_le_factorial P).trans ((Nat.factorial_le_pow _).trans
    (Nat.pow_le_pow_right Nat.card_pos (le.trans (Nat.le_mul_of_pos_right _ (Nat.log_pos one_lt_two two)))))⟩

variable {k j r : ℕ}

/-- The element `(σ, π)` of `S_k ≀ S_r`, as a permutation of the `r`-tuples of `j`-element subsets. -/
def wreath (σ : Fin r → Perm (Fin k)) (π : Perm (Fin r)) : Perm (Fin r → Set.powersetCard (Fin k) j) :=
  (MulAction.toPerm σ).trans (π.arrowCongr (.refl _))

/-- Every group between `A_k^r` and `S_k ≀ S_r` is a Cameron group. -/
theorem isCameron_of_between (hr : 1 ≤ r) (hj : 1 ≤ j) (half : 2 * j ≤ k)
    {P : Subgroup (Perm (Fin r → Set.powersetCard (Fin k) j))}
    (above : ∀ σ, (∀ i, σ i ∈ alternatingGroup (Fin k)) → wreath σ 1 ∈ P) (below : ∀ g ∈ P, ∃ σ π, g = wreath σ π) :
    IsCameron k j r P := by
  have acts (σ π) : ActsAs (k := k) (j := j) (r := r) (.refl _) (wreath σ π) σ π := fun ω i => by simp [wreath]
  refine ⟨hr, hj, half, .refl _, fun g hg => ?_, fun σ even => ⟨_, above σ even, acts σ 1⟩⟩
  obtain ⟨σ, π, rfl⟩ := below g hg
  exact ⟨σ, π, acts σ π⟩

/-- The symmetric and alternating groups in their natural action are Cameron groups. -/
theorem isCameron_of_giant (two : 2 ≤ k) {P : Subgroup (Perm (Fin k))} (giant : alternatingGroup (Fin k) ≤ P) :
    IsCameron k 1 1 P := by
  let φ : Fin k ≃ (Fin 1 → Set.powersetCard (Fin k) 1) := Set.powersetCard.ofSingleton.trans (funUnique _ _).symm
  have acts (g : Perm (Fin k)) : ActsAs φ g (fun _ => g) 1 := fun ω i =>
    Subtype.ext (by simp [φ, Set.powersetCard.ofSingleton])
  exact ⟨le_rfl, le_rfl, two, φ, fun g _ => ⟨_, _, acts g⟩,
    fun σ even => ⟨σ 0, giant (even 0), fun ω i => Subsingleton.elim 0 i ▸ acts (σ 0) ω 0⟩⟩

/-- Maróti's theorem as it is printed implies `Cameron`. There `j` is not restricted to `j ≤ k / 2`, the bound is
`m ^ (1 + ⌊log m⌋)`, and the largest of the four Mathieu groups has order 244823040. -/
theorem cameron_of_maroti
    (maroti : ∀ (Ω : Type) [Finite Ω] [Nontrivial Ω] (P : Subgroup (Perm Ω)), MulAction.IsPreprimitive P Ω →
      (∃ (k j r : ℕ) (φ : Ω ≃ (Fin r → Set.powersetCard (Fin k) j)), (∀ g ∈ P, ∃ σ π, ActsAs φ g σ π) ∧
        ∀ σ, (∀ i, σ i ∈ alternatingGroup (Fin k)) → ∃ g ∈ P, ActsAs φ g σ 1) ∨
      Nat.card P ≤ 244823040 ∨ Nat.card P < Nat.card Ω ^ (1 + Nat.log 2 (Nat.card Ω))) : Cameron := by
  refine ⟨28, fun Ω _ _ P primitive => ?_⟩
  have two : 2 ≤ Nat.card Ω := Finite.one_lt_card
  have log := Nat.log_pos one_lt_two two
  obtain ⟨k, j, r, φ, below, above⟩ | mathieu | small := maroti Ω P primitive
  · rw [Nat.card_congr φ, Nat.card_fun, Set.powersetCard.card, Nat.card_fin, Nat.card_fin] at two
    have hr : 1 ≤ r := Nat.pos_of_ne_zero (by rintro rfl; simp at two)
    have many : 1 < k.choose j := (Nat.one_lt_pow_iff (by omega)).1 two
    have hj : 1 ≤ j := Nat.pos_of_ne_zero (by rintro rfl; simp at many)
    have le : j ≤ k := not_lt.1 fun gt => by simp [Nat.choose_eq_zero_of_lt gt] at many
    have ne : j ≠ k := by rintro rfl; simp at many
    by_cases half : 2 * j ≤ k
    · exact .inl ⟨k, j, r, hr, hj, half, φ, below, above⟩
    -- Otherwise the points are named by the complements.
    have sum : k - j + j = Fintype.card (Fin k) := by rw [Fintype.card_fin]; omega
    have acts {g σ π} (h : ActsAs φ g σ π) :
        ActsAs (φ.trans (.piCongrRight fun _ => Set.powersetCard.compl sum)) g σ π := fun ω i =>
      (congrArg (Set.powersetCard.compl sum) (h ω i)).trans
        ((Set.powersetCard.mulActionHom_compl (Perm (Fin k)) (Fin k) sum).map_smul' ..)
    exact .inl ⟨k, k - j, r, hr, by omega, by omega, _, fun g hg => let ⟨σ, π, h⟩ := below g hg; ⟨σ, π, acts h⟩,
      fun σ even => let ⟨g, hg, h⟩ := above σ even; ⟨g, hg, acts h⟩⟩
  · exact .inr (mathieu.trans (le_trans (by norm_num : _ ≤ 2 ^ 28)
      ((Nat.pow_le_pow_left two _).trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  · exact .inr (small.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The trivial group on three points is not a Cameron group. -/
theorem not_isCameron_bot : ¬IsCameron k j r (⊥ : Subgroup (Perm (Fin 3))) := fun h => by
  have degree := h.degree_eq
  have order := h.isSection_alt.factorial_le h.two_le
  have := h.two_le
  have ⟨_, _, _, _⟩ := h
  rw [Nat.card_fin] at degree
  rw [Subgroup.card_bot] at order
  obtain rfl : k = 2 := by
    by_contra
    have : 6 ≤ k.factorial := Nat.factorial_le (show 3 ≤ k by omega)
    omega
  obtain rfl : j = 1 := by omega
  have : 2 ∣ 3 := degree ▸ dvd_pow_self 2 (by omega)
  omega

/-- `S_d` is in `Γ_d`. -/
theorem inGamma_top (d : ℕ) : InGamma d (⊤ : Subgroup (Perm (Fin d))) := inGamma_of_degree_le _ (Nat.card_fin d).le

/-- A larger simple alternating group is not. -/
theorem not_inGamma_alternatingGroup {d : ℕ} (five : 5 ≤ k) (lt : d < k) : ¬InGamma d (alternatingGroup (Fin k)) :=
  fun h => by
    have := (IsSection.le_thickness (k := k) .refl).trans h.thickness_le
    omega

/-- The count `λ` of Theorem 6.2 is positive for `A₅ × A₅`, acting on the cosets of its diagonal. -/
theorem copies_diagonal : 1 ≤ copies (⊤ : Subgroup (A₅ × A₅))
    (QuotientGroup.mk 1 : (A₅ × A₅) ⧸ ((MonoidHom.id A₅).prod (MonoidHom.id A₅)).range) := by
  refine HasChain.le_copies (r := 1) ⟨⊤, le_rfl, _, ⟨(MonoidHom.snd A₅ A₅).comp (Subgroup.subtype ⊤), rfl,
    fun t => ⟨⟨(t, t), trivial⟩, QuotientGroup.eq.2 ⟨t⁻¹, by simp⟩, rfl⟩, fun h fixes => ?_⟩, trivial⟩
  -- An element that fixes every coset has a central second component.
  have conj (g : A₅) : g⁻¹ * h.1.1⁻¹ * g = h.1.2⁻¹ := by
    obtain ⟨x, hx⟩ := QuotientGroup.eq.1 (fixes (g, 1) trivial)
    simpa [mul_assoc] using (congrArg Prod.fst hx).symm.trans (congrArg Prod.snd hx)
  have central : h.1.2⁻¹ ∈ Subgroup.center A₅ := Subgroup.mem_center_iff.2 fun g => by
    have := (conj g).trans (conj 1).symm
    rw [← conj 1]
    simp only [inv_one, one_mul, mul_one] at this ⊢
    conv_lhs => rw [← this]
    group
  rw [alternatingGroup.center_eq_bot (by simp)] at central
  exact inv_eq_one.1 central

/-- It is zero for `A₅` acting on itself, since the loss of `A₅` splits the orbit. -/
theorem copies_regular : copies (⊤ : Subgroup A₅) (1 : A₅) = 0 := by
  by_contra ne
  obtain ⟨r, e⟩ := Nat.exists_eq_succ_of_ne_zero ne
  obtain ⟨H, -, N, ⟨ψ, -, onto, -⟩, -⟩ : HasChain (1 : A₅) r.succ (⊤ : Subgroup A₅) := e ▸ hasChain_copies ⊤ 1
  obtain ⟨t, ht⟩ := exists_ne (1 : A₅)
  obtain ⟨h, fixes, rfl⟩ := onto t
  obtain rfl : h = 1 := Subtype.ext (by simpa using fixes)
  exact ht ψ.map_one

/-- The coloring of tuples by their orbits under a permutation group. -/
def orbitColor {V : Type} (G : Subgroup (Perm V)) (u : List V) : Set (List V) := {v | ∃ g ∈ G, v = u.map g}

theorem orbitColor_eq_iff {V : Type} {G : Subgroup (Perm V)} {u v : List V} :
    orbitColor G u = orbitColor G v ↔ ∃ g ∈ G, v = u.map g :=
  ⟨fun h => h.ge ⟨1, G.one_mem, by simp⟩, by
    rintro ⟨g, hg, rfl⟩
    exact Set.ext fun z => ⟨fun ⟨k, hk, e⟩ => ⟨k * g⁻¹, G.mul_mem hk (G.inv_mem hg), by simp [e, Function.comp_def]⟩,
      fun ⟨k, hk, e⟩ => ⟨k * g, G.mul_mem hk hg, by simp [e]⟩⟩⟩

/-- It is a coherent configuration. -/
theorem isCoherent_orbitColor {V : Type} (G : Subgroup (Perm V)) (w : ℕ) : IsCoherent w (orbitColor G) := by
  have graph {g : Perm V} {u : List V} {p} (hp : p ∈ u.zip (u.map g)) : p.2 = g p.1 := by
    rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map] at hp
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hp
    rfl
  refine ⟨fun _ _ e => ?_, fun _ _ e => ?_, fun _ _ e => ?_, fun {u _} _ _ e => ?_⟩ <;>
    obtain ⟨g, hg, rfl⟩ := orbitColor_eq_iff.1 e
  · simp
  · exact fun p hp q hq => by rw [graph hp, graph hq, g.injective.eq_iff]
  · exact fun z sub _ => orbitColor_eq_iff.2
      ⟨g, hg, by rw [List.map_map]; exact List.map_congr_left fun p hp => graph (sub hp)⟩
  · intro c
    rw [← Set.ncard_image_of_injective _ g.injective]
    refine congrArg _ (Set.ext (g.surjective.forall.2 fun a => g.injective.mem_set_image.trans ?_))
    exact Eq.congr_left (orbitColor_eq_iff.2 ⟨g, hg, rfl⟩ : orbitColor G (a :: u) = orbitColor G (g a :: u.map g))

/-- The directed triangle is a query in the sense of Definition 5.10. -/
theorem isQuery_triangle : IsQuery (orbitColor (alternatingGroup (Fin 3))) := by
  refine ⟨isCoherent_orbitColor _ _, fun u v _ _ _ _ short same => orbitColor_eq_iff.2 ?_, fun h => ?_⟩
  · match u, v, short, same with
    | [], [], _, _ => exact ⟨1, one_mem _, rfl⟩
    | [a], [b], _, _ => exact (by decide : ∀ a b : Fin 3, ∃ g : Perm (Fin 3), g.sign = 1 ∧ [b] = [a].map g) a b
  · have := orbitColor_eq_iff.1 (h [0, 1] [1, 0] (by decide) (by decide) (by simp) (by simp) (by decide) rfl)
    simp only [Perm.mem_alternatingGroup] at this
    revert this
    decide

/-- The binary repetition code of length 3 has trivial hull. -/
theorem hasTrivialHull_repetition :
    HasTrivialHull (LinearCode.ofGenerator (!![1, 1, 1] : Matrix (Fin 1) (Fin 3) (ZMod 2))) :=
  (Submodule.eq_bot_iff _).2 fun x hx => by
    obtain ⟨a, rfl⟩ := LinearCode.mem_ofGenerator.1 hx.1
    have := Codes.mem_dual_iff.1 hx.2
    clear hx
    revert a
    decide

/-- The one of length 2 is self-dual, and does not. -/
theorem not_hasTrivialHull_repetition :
    ¬HasTrivialHull (LinearCode.ofGenerator (!![1, 1] : Matrix (Fin 1) (Fin 2) (ZMod 2))) := fun h =>
  absurd ((Submodule.mem_bot _).1
    (h.le (x := ![1, 1]) ⟨Submodule.subset_span ⟨0, by decide⟩, Codes.mem_dual_iff.2 (by decide)⟩)) (by decide)

/-- A many-one reduction is a reduction with one question to the oracle. -/
theorem cookReduces_of_karpReduces {α β : Type} [Coded α] [Coded β] {A : Set α} {B : Set β} (h : A ≤ₚ B) :
    CookReduces A B := by
  classical
  obtain ⟨f, fast, right⟩ := h
  let M : OracleAlgorithm α β Bool Bool := ⟨fun _ => 1, fun a _ => f a, fun _ l => l.headD false⟩
  obtain ⟨c, question⟩ := fast.ptime.size
  have hM : M.IsPolyTime :=
    ⟨(PTime.const 1).polyTime, (fast.ptime.pull Prod.fst PTime.self.fst).polyTime,
      (PTime.headD (l := fun p : α × List Bool => p.2) PTime.self.snd (.const false)).polyTime,
      c, fun a _ _ => by simpa only [codeLength_eq] using question a⟩
  obtain ⟨k, answer⟩ := hM.psize_answers (O := fun _ q => decide (q ∈ B)) (x := fun a : α => a) PTime.self
  exact ⟨M, hM, funext fun a => decide_eq_decide.2 (right a).symm, k, by simpa only [codeLength_eq] using answer⟩

/-- On graphs with `n ≥ 2` vertices, the length of the input is absorbed by any bound `T ≥ n`. -/
theorem exists_machine {T : GraphPair → ℕ} {test : GraphPair → Bool} (fast : PolyTimeIn T test)
    (le : ∀ I : {I : GraphPair // 2 ≤ I.1}, I.1.1 ≤ T I.1) :
    ∃ (M : TuringMachine) (c : ℕ), ∀ I, 2 ≤ I.1 → M.Outputs (encode I) (encode (test I)) (T I ^ c) := by
  obtain ⟨M, c, runs⟩ := fast
  have time : PBound (fun I : {I : GraphPair // 2 ≤ I.1} => enc (T I.1)) fun I => T I.1 := PTime.pbound PTree.self
  obtain ⟨b, hb, small⟩ : Bounded (enc : ℕ → Tree) fun n => (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool) := by
    polytime
  have size := (time.of_le le).size_enc_nat
  have input := ((size.add (hb.pull_of_size _ size)).add (.const 1)).of_le (m := fun I => codeLength I.1) fun I =>
    (codeLength_eq I.1).trans_le <|
      Nat.succ_le_succ (Nat.add_le_add_left (small _ (adjacency I.1.2.1, adjacency I.1.2.2)) (enc I.1.1).size)
  obtain ⟨c', bound⟩ := (((input.add time).add (.const 1)).pow c).exists_le_pow fun I => I.2.trans (le I)
  exact ⟨M, c', fun I two => (runs I).mono (bound ⟨I, two⟩)⟩

/-- Corollary 1.2 with everything written out: one Turing machine, given two adjacency matrices on `n ≥ 2` vertices,
halts within `n ^ (c log n)` steps and says whether the graphs are isomorphic. -/
theorem turing_machine_for_graphs (schreier : Schreier) (cameron : Cameron) :
    ∃ (M : TuringMachine) (c : ℕ), ∀ n, 2 ≤ n → ∀ X Y : SimpleGraph (Fin n), ∃ answer : Bool,
      M.Outputs (encode (⟨n, X, Y⟩ : GraphPair)) (encode answer) (n ^ (c * Nat.log 2 n)) ∧
        (answer ↔ Nonempty (X ≃g Y)) := by
  obtain ⟨test, fast, right⟩ := isomorphism_of_graphs schreier cameron
  obtain ⟨M, c, runs⟩ := exists_machine fast fun I => Nat.le_self_pow (Nat.log_pos one_lt_two I.2).ne' _
  exact ⟨M, c, fun n two X Y => ⟨_, (runs ⟨n, X, Y⟩ two).mono (pow_mul' ..).ge, right n X Y⟩⟩

open Classical in
/-- The same for Corollary 1.4. The machine is not told `d`. -/
theorem turing_machine_for_bounded_degree (schreier : Schreier) (gns : GroheNeuenSchweitzer) :
    ∃ (M : TuringMachine) (c : ℕ), ∀ n, 2 ≤ n → ∀ d, 2 ≤ d → ∀ X Y : SimpleGraph (Fin n), X.maxDegree ≤ d →
      ∃ answer : Bool, M.Outputs (encode (⟨n, X, Y⟩ : GraphPair)) (encode answer) (n ^ (c * Nat.log 2 d)) ∧
        (answer ↔ Nonempty (X ≃g Y)) := by
  obtain ⟨test, fast, right⟩ := bounded_degree schreier gns
  obtain ⟨M, c, runs⟩ := exists_machine fast fun I => Nat.le_self_pow (Nat.log_pos one_lt_two (le_max_left ..)).ne' _
  refine ⟨M, c, fun n two d hd X Y le => ⟨_, (runs ⟨n, X, Y⟩ two).mono ((pow_mul' ..).ge.trans ?_), right n X Y⟩⟩
  exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt two) (Nat.mul_le_mul_left c (Nat.log_mono_right (max_le hd le)))

end GraphIsomorphism
