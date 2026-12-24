import Statements
/-!
# The running example as a polynomial commitment

Binding, completeness for a root made from the polynomial alone, and fields and sets that meet the hypotheses.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels

section
variable {B K F I : Type} [Field B] [Field K] [Field F] [Algebra B K] [Algebra B F] [Fintype K]
  [Fintype I] {Dom : Finset B}

/-- The extractor returns an honest array. -/
lemma extract_honest (hn : #Dom = 230685) (σ : Split B B I 18) (A : Solver 414 105 Dom (Fin 211) Unit)
    (pr : Projection B 23) (f : Table B ((Fin 211 × Unit) × I) 23) :
    (fun j : (Fin 211 × Unit) × I => pr.pr (σ.cmpRat (A.fracs
      (fun i c => ev (σ.asm fun u => f ((i, c), u))) univ j.1) j.2)) = f := by
  have hd : ∀ i : Fin 211 × Unit, (σ.asm fun u => (f (i, u) : B[X])).degree < (414 : ℕ) := fun i =>
    σ.asm_deg (H := 23) fun u => mem_degreeLT.1 (f _).2
  have a := A.spec (fun i c => ev (σ.asm fun u => f ((i, c), u))) univ
    ⟨1, fun i => ⟨fun c => σ.asm fun u => f ((i, c), u), one_ne_zero, by simp,
      fun c => deg_lt_mono (hd _) (by norm_num), fun c x _ => by simp⟩⟩
  funext j
  have e : A.fracs (fun i c => ev (σ.asm fun u => f ((i, c), u))) univ j.1 =
      rat (σ.asm fun u => f (j.1, u)) := by
    unfold Solver.fracs
    rw [div_eq_iff (rat_ne a.ne), ← map_mul]
    congr 1
    refine sub_eq_zero.1 (eq_zero_of_ev (S := (univ : Finset Dom)) (deg_lt_mono (n := 519)
      (deg_sub_lt (a.degP _) (mul_comm (_ : B[X]) _ ▸ deg_mul_lt a.degD (hd _) le_rfl))
        (by simp [hn])) fun x hx => ?_)
    have := a.eq j.1 x hx
    simp only [ev, eval_sub, eval_mul] at this ⊢
    rw [← this, mul_comm, sub_self]
  rw [e, ← pr.fix (f j)]
  exact congrArg _ (congrFun (σ.asmRat_inj (a₂ := fun u => rat (f (j.1, u))) (by
    rw [σ.asmRat_cmpRat, σ.asmRat_rat])) j.2)

end

section
variable {B K F I Lab : Type} [Field B] [Field K] [Field F] [Algebra B K] [Algebra B F] [Fintype K]
  [Fintype I] {Dom : Finset B}

/-- Binding: two accepted openings of one root, seed and response to two values at one point. -/
theorem example_binding [Fintype Lab] (hK : Fintype.card K = 2 ^ 64) (hF : finrank B F = 4)
    (hn : #Dom = 230685) (hL : Fintype.card Lab = 2 ^ 256) (σ : Split B B I 18) {Xb : Fin 106 → K[X]}
    (hX : IsBasis Xb) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (path : Dom → List Bool)
    {Inp : Type} [Fintype Inp] (tag : Inp → Query (ExampleColumn B K) Lab (ExampleString B K F))
    {n : ℕ} {adv : Prog Inp (Lab × ExampleBits)} (hq : adv.Bound n) :
    Pr (fun H : Inp → Lab × ExampleBits =>
      let log := adv.run tag H []
      ∃ root tr tr', ExampleAccepts σ Z Xb path log root tr ∧ ExampleAccepts σ Z Xb path log root tr' ∧
        tr.χ = tr'.χ ∧ tr.g = tr'.g ∧ tr.st.1 = tr'.st.1 ∧ tr.st.2 ≠ tr'.st.2) ≤
      n / 2 ^ 128 + 3 * n ^ 2 / 2 ^ 257 := by
  obtain ⟨A⟩ := solver_exists (Dom := Dom) (W := Fin 211) (M := Unit) 414 105
  obtain ⟨pr, -⟩ := polynomial_part B 23
  refine le_trans (Pr_mono fun H ⟨root, tr, tr', h1, h2, e1, e2, e3, e4⟩ => ?_)
    (example_noninteractive hK hF hn hL σ hX hZ A pr path tag hq)
  by_contra hn
  have a := not_not.1 fun h => hn ⟨root, tr, h1, h⟩
  have b := not_not.1 fun h => hn ⟨root, tr', h2, h⟩
  simp only [ExampleValue, Transcript.state, e1, e2, e3] at a b
  exact e4 (a.symm.trans b)

/-- Completeness as a commitment: the columns are the values of f's rows, the response is their combination
by the seeds, the extractor returns f from them, and every true value of f opens. -/
theorem example_commitment_complete (hF : finrank B F = 4) (hn : #Dom = 230685) (σ : Split B B I 18)
    {Xb : Fin 106 → K[X]} (hX : IsBasis Xb) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    {path : Dom → List Bool} (hp : path.Injective) (hl : ∀ x, (path x).length = 18)
    (A : Solver 414 105 Dom (Fin 211) Unit) (pr : Projection B 23)
    (f : Table B ((Fin 211 × Unit) × I) 23)
    (G : Query (ExampleColumn B K) Lab (ExampleString B K F) → Lab × ExampleBits) :
    let cols : Dom → ExampleColumn B K := fun x => (0, fun i c => ev (σ.asm fun u => f ((i, c), u)) x)
    let root := treeLabel G 18 0 (Function.extend path cols 0)
    ∀ n₁ χ, let a₁ := G (.first (G .init).1 root (.root n₁))
      decodeBits 13568 _ a₁.2.1 = some χ →
    ∃ g : Fin 1 → Unit → degreeLT K 519, (∀ a c, (g a c : K[X]) =
        ∑ i, exampleSeeds Xb χ a i * (σ.asm fun u => f ((i, c), u)).map (algebraMap B K)) ∧
      (fun j : (Fin 211 × Unit) × I => pr.pr (σ.cmpRat (A.fracs (fun i c x => (cols x).2 i c)
        (agree (fun a c x => (cols x).1 a c) (fun i c x => (cols x).2 i c) (exampleSeeds Xb χ)
          fun a c => g a c) j.1) j.2)) = f ∧
    ∀ st, ExampleValue σ st f → ∃ h, ∀ n₂ (ζ : Z), let a₂ := G (.chain 1 a₁.1 (.response g st h n₂))
      decodeBits 135 _ a₂.2.2.1 = some ζ →
    ∃ g₂, ∀ n₃ q, let a₃ := G (.chain 2 a₂.1 (.second g₂ n₃))
      decodeBits 252 _ a₃.2.2.2 = some q →
    ∃ log tr, log.length = 4 + 13 * 19 ∧ (∀ e ∈ log, e.2 = G e.1) ∧
      ExampleAccepts σ Z Xb path log root tr ∧ (tr.χ, tr.g, tr.st, tr.q) = (χ, g, st, q) := by
  have := Module.finite_of_finrank_pos (hF ▸ four_pos : 0 < finrank B F)
  intro cols root n₁ χ a₁ h₁
  let c : List Bool → ExampleColumn B K := Function.extend path cols 0
  have hz : ∀ a i, (exampleSeeds Xb χ a i).natDegree ≤ 105 := fun a i =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans
      (natDegree_le_iff_degree_le.2 (Order.le_of_lt_succ (by exact_mod_cast hX.2 j)))
  let g : Fin 1 → Unit → degreeLT K 519 := fun a c =>
    ⟨∑ i, exampleSeeds Xb χ a i * (σ.asm fun u => f ((i, c), u)).map (algebraMap B K), mem_degreeLT.2
      (deg_sum_lt _ fun i _ => deg_mul_lt (n := 414) (hz a i) (by
        rw [degree_map]; exact σ.asm_deg (H := 23) fun u => mem_degreeLT.1 (f _).2) le_rfl)⟩
  have hS : agree (fun a c x => (cols x).1 a c) (fun i c x => (cols x).2 i c) (exampleSeeds Xb χ)
      (fun a c => g a c) = univ := by
    ext x; simp [agree, g, cols, ev_sum, ev_map]
  refine ⟨g, fun _ _ => by simp only [g], by rw [hS]; exact extract_honest hn σ A pr f, fun st hf => ?_⟩
  have hc := second_inner_complete (Dom := Dom) σ (εζ := 127 / #Z) (Z := Z) (π := .done st)
    (Adm := fun st : F × F => {h | h.eval (aeval st.1 σ.sg) = st.2})
    (fun (o : F × F) ζ h => realises_product σ (hZ ζ h) (fun i : Fin 211 × Unit => o.1 ^ (414 * i.1 : ℕ))
      fun u => aeval o.1 (σ.b u : B[X])) f (by
      refine Eq.trans ?_ hf
      rw [fold_eval, Fintype.sum_prod_type (α₂ := I)]
      simp only [Split.asm, map_sum, map_mul, mul_sum, mul_assoc, aeval_algHom_apply])
  rw [hF] at hc
  obtain ⟨h, hc⟩ := hc
  refine ⟨h, fun n₂ ζ => ?_⟩
  intro a₂ h₂
  obtain ⟨g₂, ok, eqs⟩ := hc ζ
  refine ⟨g₂, fun n₃ q => ?_⟩
  intro a₃ h₃
  choose l l1 l2 l3 using fun j : Fin 13 => tree_path G (path (q j)) 0 c
  refine ⟨(.chain 2 a₂.1 (.second g₂ n₃), a₃) :: (.chain 1 a₁.1 (.response g st h n₂), a₂) ::
    (.first (G .init).1 (treeLabel G 18 0 c) (.root n₁), a₁) :: (.init, G .init) ::
    (List.ofFn l).flatten, ⟨χ, g, st, _, q⟩, ?_, ?_, ⟨⟨3, a₃.1, ?_⟩, cols, ?_,
      ok, fun x _ => ⟨hS.ge (mem_univ x), fun E hE => eqs E hE x⟩⟩, rfl⟩
  · simp [List.length_flatten, List.sum_ofFn, l1, hl]
  · simp only [List.mem_cons, List.mem_flatten, List.mem_ofFn]
    rintro e (rfl | rfl | rfl | rfl | ⟨_, ⟨j, rfl⟩, he⟩)
    exacts [rfl, rfl, rfl, rfl, l2 j e he]
  · refine Chain.chain (i := 2) (a := a₃) (s := .second g₂ n₃) (Chain.chain (i := 1) (a := a₂)
      (s := .response g st h n₂) (Chain.first (a₀ := G .init) (a := a₁) (s := .root n₁)
        (root := treeLabel G 18 0 c) ?_ ?_ (congrArg (Option.map _) h₁)) ?_
        (by exact congrArg (Option.map _) h₂)) ?_ (by exact congrArg (Option.map _) h₃) <;> simp
  · rintro _ ⟨j, rfl⟩
    have := l3 j
    rw [hl, show c (path (q j)) = cols (q j) from hp.extend_apply _ _ _] at this
    exact this _ fun e he => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, he⟩))))
end

section Witness
abbrev B0 : Type := GaloisField 2 32
abbrev K0 : Type := FiniteField.Extension B0 2 2
abbrev F0 : Type := FiniteField.Extension B0 2 4

lemma card_B0 : Nat.card B0 = 2 ^ 32 := GaloisField.card 2 32 (by norm_num)

/-- In an extension of degree 4, an element that is no generator is a root of X^(q²) - X. -/
lemma nongen {B F : Type} [Field B] [Field F] [Algebra B F] [Finite F] (h4 : finrank B F = 4) {ζ : F}
    (h : ¬ IsGenerator B ζ) : ζ ^ (Nat.card B ^ 2) = ζ := by
  have := Module.finite_of_finrank_pos (h4 ▸ four_pos : 0 < finrank B F)
  set E := IntermediateField.adjoin B {ζ}
  have m := Module.finrank_mul_finrank B E F
  have h1 : finrank E F ≠ 1 := fun e => h (IntermediateField.finrank_eq_one_iff_eq_top.1 e)
  have hc : Nat.card E = Nat.card B ^ finrank B E := Module.natCard_eq_pow_finrank
  have : Fintype E := Fintype.ofFinite E
  have hp := fun n => congrArg Subtype.val (FiniteField.pow_card_pow (K := E) n
    ⟨ζ, IntermediateField.mem_adjoin_simple_self B ζ⟩)
  rw [Fintype.card_eq_nat_card, hc] at hp
  rw [h4] at m
  have hd : finrank B E = 1 ∨ finrank B E = 2 := by
    have := Nat.le_of_dvd four_pos (Dvd.intro _ m)
    generalize finrank B E = d at *
    interval_cases d <;> omega
  rcases hd with e | e <;> rw [e] at hp
  · simpa using hp 2
  · simpa using hp 1

/-- The hypotheses of the three theorems on the running example hold together, with all generators as
Z, and an honest answer decodes with probability at least 2^-8 for ζ and 2^-21 for the points. -/
theorem example_witness : ∃ (_ : Fintype K0) (Dom : Finset B0) (_ : Split B0 B0 (Fin 18) 18) (Xb : Fin 106 → K0[X])
    (Z : Finset F0) (path : Dom → List Bool), Fintype.card K0 = 2 ^ 64 ∧ finrank B0 F0 = 4 ∧ #Dom = 230685 ∧
    IsBasis Xb ∧ (∀ ζ ∈ Z, IsGenerator B0 ζ) ∧ 2 ^ 128 - 2 ^ 64 ≤ #Z ∧ path.Injective ∧
    (∀ x, (path x).length = 18) ∧ 1 / 2 ^ 8 ≤ Pr (fun x => (decodeBits 135 Z x).isSome) ∧
    1 / 2 ^ 21 ≤ Pr (fun x => (decodeBits 252 (Fin 13 → Dom) x).isSome) := by
  have fK : Fintype K0 := Fintype.ofFinite _
  have : Fintype B0 := Fintype.ofFinite _
  have : Fintype F0 := Fintype.ofFinite _
  have hF : Fintype.card F0 = 2 ^ 128 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, card_B0, ← pow_mul]
  have h4 : finrank B0 F0 = 4 := FiniteField.finrank_extension _ _ _
  obtain ⟨Dom, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset B0)) (n := 230685) (by
    rw [card_univ, Fintype.card_eq_nat_card, card_B0]; norm_num)
  obtain ⟨σ, -⟩ := monomial_split (B := B0) (μ := 18) (by norm_num)
  obtain ⟨e⟩ : Nonempty (Dom ↪ (Fin 18 → Bool)) := Function.Embedding.nonempty_of_card_le (by simp [hD])
  have hZ : 2 ^ 128 - 2 ^ 64 ≤ #{ζ : F0 | IsGenerator B0 ζ} := by
    have a := card_filter_add_card_filter_not (s := (univ : Finset F0)) (IsGenerator B0 ·)
    have hne : (X ^ 2 ^ 64 - X : F0[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F0 (by norm_num)
    have b : #{ζ : F0 | ¬ IsGenerator B0 ζ} ≤ (X ^ 2 ^ 64 - X : F0[X]).natDegree :=
      card_le_degree_of_subset_roots fun ζ hζ => (mem_roots hne).2 (by
        have := nongen h4 (mem_filter.1 hζ).2
        rw [card_B0, ← pow_mul] at this
        simp only [IsRoot, eval_sub, eval_pow, eval_X]
        exact sub_eq_zero.2 this)
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq F0 (by norm_num)] at b
    rw [card_univ, hF] at a
    omega
  have hZ' : #{ζ : F0 | IsGenerator B0 ζ} ≤ 2 ^ 128 := hF ▸ card_le_univ _
  refine ⟨fK, Dom, σ, fun j => X ^ (j : ℕ), univ.filter (IsGenerator B0 ·), fun x => List.ofFn (e x), ?_, h4, hD,
    ⟨?_, fun j => by rw [degree_X_pow]; exact_mod_cast j.2⟩, fun ζ h => (mem_filter.1 h).2, hZ,
    List.ofFn_injective.comp e.injective, fun x => by simp, ?_, ?_⟩
  · rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, card_B0, ← pow_mul]
  · simpa [Function.comp_def, monomial_one_right_eq_X_pow] using
      (basisMonomials K0).linearIndependent.comp (fun j : Fin 106 => (j : ℕ)) Fin.val_injective
  · rw [example_decoding (by rw [Fintype.card_coe]; exact hZ'.trans (by norm_num)), Fintype.card_coe,
      le_div_iff₀ (by positivity)]
    have : ((2 ^ 128 - 2 ^ 64 : ℕ) : ℝ) ≤ #{ζ : F0 | IsGenerator B0 ζ} := by exact_mod_cast hZ
    refine le_trans ?_ this
    norm_num
  · rw [example_decoding (by simp [hD]), Fintype.card_fun, Fintype.card_coe, hD]
    norm_num
end Witness
#print axioms example_binding
#print axioms example_commitment_complete
#print axioms example_witness
end PolyMultLevels
