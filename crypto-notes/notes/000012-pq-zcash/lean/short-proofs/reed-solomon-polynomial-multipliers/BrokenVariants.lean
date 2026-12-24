import ExampleCommitment
/-!
# Broken variants

Each theorem here weakens a hypothesis, a term of a bound or a check of the verifier, and shows that the
result is then false.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels.Broken

/-! ## Theorem 1 -/
section
variable {K Ω : Type} [Field K] [Fintype K] [Field Ω] [Algebra K Ω] {Dom : Finset K}

/-- Part (b) without "Lagrange or A ≥ k + 3r": k = 1, r = 2, w = 2, n = A = 6. -/
theorem needs_three (hK : 8 < Fintype.card K) (h0 : (0 : K) ∉ Dom) (hn : #Dom = 6) :
    ∃ U : Fin 2 → Dom → K, ((2 : ℕ) / Fintype.card K : ℝ) ^ (2 + 1) * (#Dom).choose (1 + 2 * 2 + 1) /
        (6 - (2 + 1)).choose (1 + 2) < Pr fun χ : Fin (2 + 1) → K × K => ¬ Basic Ω 1 2 6 0 U
      (fun i => ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * X ^ (j : ℕ)) True := by
  obtain ⟨U, -, h1, h2⟩ := tight_three (Dom := Dom) (S := univ) (k := 1) (r := 2) Ω le_rfl (by norm_num) h0
    (by simp [hn])
  refine ⟨U, lt_of_lt_of_le ?_ (h2.trans (Pr_mono fun χ ⟨g, g1, g2⟩ hb => ?_))⟩
  · have : (8 : ℝ) < Fintype.card K := by exact_mod_cast hK
    rw [hn]; norm_num [Nat.choose]; field_simp; linarith
  · obtain ⟨D, P, f, -⟩ := (hb g g1 univ (by simp [hn]) g2).2 trivial
    exact h1 ⟨D, P, f⟩

/-- η = 1/Q in place of w/Q for powers: k = 1, r = 0, w = 2, n = A = 2. -/
theorem needs_w (hn : #Dom = 2) :
    ∃ U : Fin 2 → Dom → K, (1 / Fintype.card K : ℝ) ^ (0 + 1) * (#Dom).choose (1 + 2 * 0 + 1) /
        (2 - (0 + 1)).choose (1 + 0) < Pr fun χ : Fin (0 + 1) → K × K => ¬ Basic Ω 1 0 2 0 U
      (fun i => ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * X ^ (j : ℕ)) True := by
  obtain ⟨h1, h2⟩ := tight_infinity (Dom := Dom) (k := 1) (r := 0) (d := 1) le_rfl le_rfl (by simp [hn])
    ![0, 1] (Rt := {0}) (by simp)
  refine ⟨fun i x => ![0, 1] i * (x : K) ^ (1 - 1 + 1), lt_of_lt_of_le ?_ (h2.trans (Pr_mono fun χ ⟨g, g1, g2⟩ hb => ?_))⟩
  · have : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
    rw [hn]; norm_num; field_simp; linarith
  · obtain ⟨D, P, f, -⟩ := (hb g g1 univ (by simp [hn]) g2).2 trivial
    have := h1 1 D P (by simp) f
    omega

/-- The conclusion fails for some rows and challenge at any size: X^(k+r) with the zero challenge. -/
theorem basic_can_fail {k r As : ℕ} (hA : k + 2 * r + 1 ≤ #Dom) (hA' : As ≤ #Dom) :
    ¬ Basic Ω k r As (0 : Dom → K) (fun (_ : Unit) (x : Dom) => (x : K) ^ (k + r)) 0 True := fun hb => by
  obtain ⟨D, P, f, -⟩ := (hb 0 (by simp) univ (by simpa using hA') (by simp)).2 trivial
  have e : D * X ^ (k + r) - P () = 0 := eq_zero_of_ev (S := (univ : Finset Dom))
    (deg_lt_mono (n := k + 2 * r + 1) (deg_sub_lt (deg_mul_lt (n := k + r + 1) f.degD
      (by rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_self _) (by omega))
      (deg_lt_mono (f.degP ()) (by omega))) (by simpa using hA)) fun x hx => by
    have := f.eq () x hx
    simp only [ev, eval_sub, eval_mul, eval_pow, eval_X] at this ⊢
    exact sub_eq_zero.2 this
  have := f.degP ()
  rw [← sub_eq_zero.1 e, degree_mul, degree_X_pow, degree_eq_natDegree f.ne] at this
  norm_cast at this
  omega
end

/-! ## The checks of the running example -/
lemma pick {α : Type} [Fintype α] [Nonempty α] {bad : α → Prop} {ε : ℝ} (h : Pr bad ≤ ε) (h1 : ε < 1) :
    ∃ c, ¬ bad c := by
  by_contra hn
  have : Pr bad = 1 := by
    unfold Pr
    rw [filter_true_of_mem fun a _ => not_not.1 fun h => hn ⟨a, h⟩, card_univ]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  linarith

section
variable {B K F I : Type} [Field B] [Field K] [Field F] [Algebra B K] [Algebra B F] [Fintype K]
  [Fintype I] {Dom : Finset B}

/-- The opening with its three checks switched: h ∈ C (a), Φ(g₂) = h(ζ) (b), the test of g₂ at the points (c). -/
noncomputable def opening (a b c : Prop) (σ : Split B B I 18) (Z : Finset F) (st : F × F) :
    Proto (Final (Fin 211 × Unit) B) :=
  .send (degreeLT F 23) fun h => .coin (127 / #Z) Z fun ζ => .send (degreeLT B 468) fun g₂ =>
  .done ⟨(a → h.1.eval (aeval st.1 σ.sg) = st.2) ∧
      (b → ∑ u, aeval st.1 (σ.b u : B[X]) * aeval ζ.1 (σ.cmp g₂ u) = h.1.eval ζ.1),
    {E | c ∧ E = linEq g₂.1 fun i : Fin 211 × Unit => aeval σ.sg (rep B ζ.1 (st.1 ^ (414 * i.1 : ℕ)))}⟩

/-- The statement of example_numbers for that opening. -/
def Claim (a b c : Prop) (σ : Split B B I 18) (Z : Finset F) (Xb : Fin 106 → K[X])
    (A : Solver 414 105 Dom (Fin 211) Unit) (pr : Projection B 23) : Prop :=
  (compile Set.univ (1 / 2 ^ 141) (exampleSeeds Xb) 519 (fun _ st => opening a b c σ Z st)
    (1 / 2 ^ 108) (fun x : Fin 13 → Dom => Set.range x) fun U S => some fun j : (Fin 211 × Unit) × I =>
      pr.pr (σ.cmpRat (A.fracs U S j.1) j.2)).Knowledge (ExampleValue σ)

/-- With all three checks it is example_numbers. -/
theorem all_checks (hK : Fintype.card K = 2 ^ 64) (hF : finrank B F = 4) (hn : #Dom = 230685)
    (σ : Split B B I 18) {Xb : Fin 106 → K[X]} (hX : IsBasis Xb) {Z : Finset F}
    (hZ : ∀ ζ ∈ Z, IsGenerator B ζ) (A : Solver 414 105 Dom (Fin 211) Unit) (pr : Projection B 23) :
    Claim True True True σ Z Xb A pr := by
  have := example_numbers hK hF hn σ hX hZ A pr
  unfold Claim opening
  simp only [true_and, forall_const, Set.setOf_eq_eq_singleton]
  exact this

lemma value_zero (σ : Split B B I 18) : ¬ ExampleValue σ ((0, 1) : F × F) 0 := by
  simp [ExampleValue, Split.asm]

/-- Zero rows and a prover for the false value 1 at the point 0 break the claim. -/
lemma break_of {a b c : Prop} (hn : #Dom = 230685) (σ : Split B B I 18) {Z : Finset F} (hZ : 127 < #Z)
    (Xb : Fin 106 → K[X]) (A : Solver 414 105 Dom (Fin 211) Unit) (pr : Projection B 23)
    (h : degreeLT F 23) (ha : a → h.1.eval (aeval (0 : F) σ.sg) = 1) (g : Z → degreeLT B 468)
    (hb : b → ∀ ζ : Z, ∑ u, aeval (0 : F) (σ.b u : B[X]) * aeval ζ.1 (σ.cmp (g ζ) u) = h.1.eval ζ.1)
    (hc : c → g = 0) : ¬ Claim a b c σ Z Xb A pr := fun hk => by
  have : Nonempty Z := (card_pos.1 (by omega)).to_subtype
  have : Nonempty Dom := (card_pos.1 (by omega)).to_subtype
  obtain ⟨bad, b1, b2⟩ := hk (⟨0, trivial⟩, 0)
  obtain ⟨χ, hχ⟩ := pick b1 (by push_cast; norm_num)
  obtain ⟨bad, b1, b3⟩ := b2 χ hχ 0 (0, 1) h
  obtain ⟨ζ, hζ⟩ := pick b1 (by
    push_cast; rw [div_lt_one (by exact_mod_cast (by omega : 0 < #Z))]; exact_mod_cast hZ)
  obtain ⟨bad, b1, b4⟩ := b3 ζ hζ (g ζ)
  obtain ⟨q, hq⟩ := pick b1 (by push_cast; norm_num)
  have hS : agree (0 : Fin 1 → Unit → Dom → K) (0 : Fin 211 → Unit → Dom → B) (exampleSeeds Xb χ)
      (fun a c => ((0 : Fin 1 → Unit → degreeLT K 519) a c : K[X])) = univ := by
    ext x; simp [agree]
  obtain ⟨w, hw, hr⟩ := b4 q hq ⟨⟨ha, fun h => hb h ζ⟩, fun x _ => ⟨hS ▸ mem_univ x, by
    rintro E ⟨h1, rfl⟩
    rw [hc h1, atPoint_linEq]; simp⟩⟩
  have e := extract_honest hn σ A pr 0
  have e0 : (fun (i : Fin 211) (c : Unit) => (ev (σ.asm fun u =>
      ((0 : Table B ((Fin 211 × Unit) × I) 23) ((i, c), u) : B[X])) : Dom → B)) = 0 := by
    funext i c x; simp [Split.asm]
  rw [e0] at e
  obtain rfl := Option.some.inj hw
  refine value_zero (F := F) σ ?_
  rw [← e, ← hS]
  exact hr

variable (hn : #Dom = 230685) (σ : Split B B I 18) {Z : Finset F} (hZ : 127 < #Z)
  (Xb : Fin 106 → K[X]) (A : Solver 414 105 Dom (Fin 211) Unit) (pr : Projection B 23)
include hn hZ

/-- Without h ∈ C the claim is false. -/
theorem needs_claim : ¬ Claim False True True σ Z Xb A pr :=
  break_of hn σ hZ Xb A pr 0 False.elim 0 (fun _ ζ => by
    have : σ.cmp 0 = 0 := by simpa [Split.asm] using σ.cmp_asm 0
    simp [this]) fun _ => rfl

/-- Without Φ(g₂) = h(ζ) the claim is false. -/
theorem needs_phi : ¬ Claim True False True σ Z Xb A pr :=
  break_of hn σ hZ Xb A pr ⟨1, mem_degreeLT.2 (by simp)⟩ (fun _ => by simp) 0 False.elim fun _ => rfl

/-- Without the test of g₂ at the points the claim is false. -/
theorem needs_points : ¬ Claim True True False σ Z Xb A pr := by
  refine break_of hn σ hZ Xb A pr ⟨1, mem_degreeLT.2 (by simp)⟩ (fun _ => by simp)
    (fun _ => ⟨1, mem_degreeLT.2 (by simp)⟩) (fun _ ζ => ?_) False.elim
  have hc : ∀ u, ∃ c, σ.cmp 1 u = C c := fun u => ⟨_, eq_C_of_degree_le_zero
    (Order.le_of_lt_succ (σ.cmp_deg (H := 1) (p := 1) (by simp) u))⟩
  choose c hc using hc
  have := congrArg (aeval (0 : F)) (σ.asm_cmp 1)
  simpa [Split.asm, hc] using this

/-- Without the test of g at the points the claim is false, for every solver: one table holds two arrays. -/
theorem needs_g (hF : finrank B F = 4) (hG : ∀ ζ ∈ Z, IsGenerator B ζ) :
    ¬ ((commit Set.univ (1 / 2 ^ 141) (exampleSeeds Xb) 519 fun _ st => opening True True True σ Z st).bind
      fun p => .coin (1 / 2 ^ 108) (Fin 13 → Dom) fun q => .done ⟨p.st, p.fin.ok ∧ ∀ x ∈ Set.range q,
        ∀ E ∈ p.fin.eqs, atPoint E x (fun i => p.U i.1 i.2 x) = 0, some fun j : (Fin 211 × Unit) × I =>
          pr.pr (σ.cmpRat (A.fracs p.U p.S j.1) j.2)⟩).Knowledge (ExampleValue σ) := fun hk => by
  have := Module.finite_of_finrank_eq_succ hF
  have : Nonempty Z := (card_pos.1 (by omega)).to_subtype
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset Dom)) (n := 1000) (by simp [hn])
  obtain ⟨bad, b1, b2⟩ := hk (⟨0, trivial⟩, fun i _ x => if i = 0 ∧ x ∈ T then 1 else 0)
  obtain ⟨χ, hχ⟩ := pick b1 (by push_cast; norm_num)
  have key : ∀ (c : B) (S : Finset Dom), 1000 ≤ #S → (∀ x ∈ S, (if x ∈ T then 1 else 0) = c) →
      ExampleValue σ ((0, algebraMap B F c) : F × F) fun j : (Fin 211 × Unit) × I => pr.pr (σ.cmpRat (A.fracs
        (fun i _ x => if i = 0 ∧ x ∈ T then 1 else 0) (agree (0 : Fin 1 → Unit → Dom → K)
          (fun i _ x => if i = 0 ∧ x ∈ T then 1 else 0) (exampleSeeds Xb χ)
          fun a c => ((0 : Fin 1 → Unit → degreeLT K 519) a c : K[X])) j.1) j.2) := fun c S hS hc => by
    obtain ⟨bad, b1, b3⟩ := b2 χ hχ 0 (0, algebraMap B F c)
      ⟨C (algebraMap B F c), mem_degreeLT.2 (degree_C_le.trans_lt (by norm_num))⟩
    obtain ⟨ζ, hζ⟩ := pick b1 (by
      push_cast; rw [div_lt_one (by exact_mod_cast (by omega : 0 < #Z))]; exact_mod_cast hZ)
    obtain ⟨bad, b1, b4⟩ := b3 ζ hζ ⟨C c, mem_degreeLT.2 (degree_C_le.trans_lt (by norm_num))⟩
    obtain ⟨q, hq, hb⟩ : ∃ q ∈ Fintype.piFinset fun _ : Fin 13 => S, ¬ bad q := by
      by_contra! h
      have h1 : 1000 ^ 13 ≤ #{q | bad q} := ((Nat.pow_le_pow_left hS 13).trans_eq (by simp)).trans
        (card_le_card fun q hq => mem_filter.2 ⟨mem_univ _, h q hq⟩)
      have h2 : (1000 : ℝ) ^ 13 ≤ #{q | bad q} := by exact_mod_cast h1
      unfold Pr at b1
      rw [Fintype.card_fun, Fintype.card_coe, hn, div_le_iff₀ (by norm_num)] at b1
      have := h2.trans b1
      norm_num at this
    obtain ⟨w, hw, hr⟩ := b4 q hb ⟨⟨fun _ => by simp, fun _ => by
      have hc : ∀ u, ∃ a, σ.cmp (C c) u = C a := fun u => ⟨_, eq_C_of_degree_le_zero
        (Order.le_of_lt_succ (σ.cmp_deg (H := 1) (p := C c) (degree_C_le.trans_lt (by norm_num)) u))⟩
      choose a ha using hc
      have := congrArg (aeval (0 : F)) (σ.asm_cmp (C c))
      simpa [Split.asm, ha] using this⟩, by
      rintro _ ⟨j, rfl⟩ E ⟨-, rfl⟩
      have r1 : rep B ζ.1 (1 : F) = 1 := by simpa using rep_unique (q := 1) (hG ζ ζ.2) (by simp [hF])
      rw [atPoint_linEq, Fintype.sum_prod_type, sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
      simpa [r1] using (hc _ (Fintype.mem_piFinset.1 hq j)).symm⟩
    obtain rfl := Option.some.inj hw
    exact hr
  have a := key 1 T hT.ge fun x hx => if_pos hx
  have b := key 0 Tᶜ (by simp [card_compl, hT, hn]) fun x hx => if_neg (mem_compl.1 hx)
  simp only [ExampleValue, map_one, map_zero] at a b
  exact one_ne_zero (a.symm.trans b)
end

/-! ## The collision term of Theorem 5: with one label, a tree opens both ways -/
def π₀ : Proto Bool := .send Bool fun m => .coin 0 Unit fun _ => .done m
def fmt₀ : π₀.Format Bool (Unit × Unit) := (some, fun _ => (fun _ => some (), fun _ => ()))
def tag₀ : Fin 5 → Query Bool Unit Bool := ![.leaf true, .leaf false, .init, .first () () true, .first () () false]
def adv₀ : Prog (Fin 5) (Unit × Unit) :=
  .ask 0 fun _ => .ask 1 fun _ => .ask 2 fun _ => .ask 3 fun _ => .ask 4 fun _ => .stop

/-- The hypotheses of noninteractive_general hold with ε = 0 and n = 5, and the event is certain. -/
theorem needs_collisions : (∀ U : Unit → Bool, π₀.RBR fun m => U () = m → U () = m) ∧ π₀.Ground 0 fmt₀ ∧
    adv₀.Bound 5 ∧ ∀ H : Fin 5 → Unit × Unit, let log := adv₀.run tag₀ H []
      ∃ root m, Accepts log ⟨π₀, fmt₀⟩ (fun _ : Unit => []) (fun _ => Set.univ) (fun m U => U () = m) root m ∧
        ¬ descent log (fun _ : Unit => []) root () = m := by
  refine ⟨fun _ => Proto.rbr_of_forall (fun _ => id) _, fun _ => ⟨⟨1, by simp, fun _ => by
    simpa using Pr_le_one _⟩, fun _ => trivial⟩, fun _ _ _ _ _ => trivial, fun H => ?_⟩
  intro log
  refine ⟨(), !descent log (fun _ : Unit => []) () (), ?_, by simp⟩
  generalize (!descent log (fun _ : Unit => []) () ()) = m
  refine ⟨⟨1, (), Chain.first (a₀ := ((), ())) (a := ((), ())) (s := m) ?_ ?_ rfl⟩, fun _ => m,
    fun _ _ => Path.leaf (a := ((), ())) ?_, rfl⟩ <;> cases m <;> simp [log, adv₀, Prog.run, tag₀]
#print axioms needs_three
#print axioms needs_w
#print axioms basic_can_fail
#print axioms all_checks
#print axioms needs_claim
#print axioms needs_phi
#print axioms needs_points
#print axioms needs_g
#print axioms needs_collisions
end PolyMultLevels.Broken
