import SeedStatements
/-! Runs that reach the events of the statements, and variants of the statements that are false. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace SeedParamCount.Witness

/-- Commit one symbol, draw a coin, read the symbol, accept if equal. No statement has a witness. -/
noncomputable def toy (C : Type) [Fintype C] : Iop Unit C (Unit × Prop) :=
  .commit <| .coin (1 / Fintype.card C) C fun c => .read 0 () fun u => .done ((), u = c)
def toyFmt (C Lab : Type) [Fintype C] : (toy C).Format Unit (Lab × C) := (fun a => some a.2, fun _ _ => ())
lemma Pr_eq1 {C : Type} [Fintype C] (u : C) : Pr (fun c => c = u) ≤ 1 / Fintype.card C := by
  simpa using Pr_le_of_card (E := fun c => c = u) (n := 1) (card_le_one.2 fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
lemma toy_knows (C : Type) [Fintype C] [Inhabited C] : Knows (toy C) [] (fun _ _ => ()) fun _ _ => False :=
  fun U => ⟨fun c => c = U (), by simpa using Pr_eq1 (U ()), fun c h => ⟨List.nil_prefix, fun e => h e.symm⟩⟩
lemma toy_labels (C : Type) [Fintype C] : Labels (fun ε => (fun _ => 1 : ℝ≥0 → ℝ≥0) ε * ε ≤ 1 / Fintype.card C) (toy C) :=
  ⟨by simp, fun _ _ => trivial⟩
lemma toy_decodes (C Lab : Type) [Fintype C] [Fintype Lab] : Decodes (fun _ => 1) (toy C) (toyFmt C Lab) :=
  ⟨fun c => Pr_prod_le' (E := fun a : Lab × C => some a.2 = some c) (by positivity) fun _ => by simpa using Pr_eq1 c,
    fun _ _ => trivial⟩

/-- The inputs of the oracle: a leaf, the start, a chain query. -/
abbrev In (C Lab : Type) := C ⊕ Option (Lab × Lab)
def tg {C Lab : Type} : In C Lab → Query C Lab (ℕ × Unit)
  | .inl c => .leaf c
  | .inr none => .init
  | .inr (some p) => .first p.1 p.2 (0, ())
/-- Commit to u, then ask for the coin. -/
def guess {C Lab : Type} (u : C) : Prog (In C Lab) (Lab × C) :=
  .ask (.inl u) fun a => .ask (.inr none) fun b => .ask (.inr (some (b.1, a.1))) fun _ => .stop

lemma guess_fails {C Lab : Type} [Fintype C] [Inhabited C] (u : C) (H : In C Lab → Lab × C)
    (h : (H (.inr (some ((H (.inr none)).1, (H (.inl u)).1)))).2 = u) :
    Fails (toy C) (toyFmt C Lab) (fun _ => []) (fun _ _ => ()) (fun _ _ => False) ((guess u).run tg H []) := by
  refine ⟨1, _, ⟨.read 0 () fun w => .done ((), w = (H (.inr (some ((H (.inr none)).1, (H (.inl u)).1)))).2), fun _ => (), [(H (.inl u)).1]⟩, (), ((), True), .step (s := ()) (.init (a := H (.inr none)) (by simp [guess, Prog.run, tg]))
    (a := H (.inr (some ((H (.inr none)).1, (H (.inl u)).1)))) (rt := (H (.inl u)).1) (by simp [guess, Prog.run, tg])
    ⟨_, rfl, rfl⟩, ⟨_, u, rfl, .leaf (by simp [guess, Prog.run, tg]), ?_⟩, trivial, not_false⟩
  simp [Iop.Ends, h]

/-- The event of `compiled` is reachable: probability at least 1/2 for a binary coin. -/
theorem toy_half (Lab : Type) [Fintype Lab] [Nonempty Lab] : 1 / 2 ≤ Pr fun H : In Bool Lab → Lab × Bool =>
    Fails (toy Bool) (toyFmt Bool Lab) (fun _ => []) (fun _ _ => ()) (fun _ _ => False) ((guess true).run tg H []) := by
  let E := fun (b : Bool) (H : In Bool Lab → Lab × Bool) => (H (.inr (some ((H (.inr none)).1, (H (.inl true)).1)))).2 = b
  let e : (In Bool Lab → Lab × Bool) ≃ (In Bool Lab → Lab × Bool) :=
    Function.Involutive.toPerm (fun H x => ((H x).1, !(H x).2)) fun H => by simp
  have s : Pr (E false) = Pr (E true) := (Pr_congr fun H => show _ = false ↔ (!_) = true by simp; rfl).trans (Pr_equiv e (E true))
  have t := Pr_or_le (E false) (E true)
  have u : Pr (fun H => E false H ∨ E true H) = 1 := by
    rw [Pr_congr (F := fun _ => True) fun H => by simp [E]]; simp [Pr]
  exact le_trans (by linarith) (Pr_mono (E := E true) fun H h => guess_fails true H h)

/-- `compiled` without the term m ε is false (3·9/(2·32) < 1/2), while all its hypotheses hold. -/
theorem no_round_term_false (Lab : Type) [Fintype Lab] [Nonempty Lab] (hL : Fintype.card Lab = 32) : ¬ (Pr fun H : In Bool Lab → Lab × Bool =>
    Fails (toy Bool) (toyFmt Bool _) (fun _ => []) (fun _ _ => ()) (fun _ _ => False) ((guess true).run tg H [])) ≤
      3 * (3 : ℕ) ^ 2 / (2 * Fintype.card Lab) := fun h => by
  have k := (toy_half Lab).trans h
  rw [hL] at k; norm_num at k

/-- The hypotheses of `compiled` hold for this proof. -/
theorem toy_meets (Lab : Type) [Fintype Lab] : Knows (toy Bool) [] (fun _ _ => ()) (fun _ _ => False) ∧
    Labels (fun ε => (fun _ => 1 : ℝ≥0 → ℝ≥0) ε * ε ≤ 1 / Fintype.card Bool) (toy Bool) ∧
    Decodes (fun _ => 1) (toy Bool) (toyFmt Bool Lab) ∧ (guess (Lab := Lab) true).Bound 3 :=
  ⟨toy_knows Bool, toy_labels Bool, toy_decodes Bool Lab, fun _ _ _ => trivial⟩
example := SeedStatements.compiled (toy_meets (Fin 32)).1 (toy_meets (Fin 32)).2.1 (toy_meets (Fin 32)).2.2.1
  (fun _ => []) tg (toy_meets (Fin 32)).2.2.2

/-- A chain whose queries leave out the root. -/
inductive WeakChain {Pos Col Out Str Lab Ext : Type} (opens : Lab → Pos → Col → Prop) (log : Log Col Lab Ext (ℕ × Str))
    (start : Iop.Place Pos Col Out Str (Lab × Ext) Lab) : ℕ → Lab → Iop.Place Pos Col Out Str (Lab × Ext) Lab → Prop
  | init {a} : (.init, a) ∈ log → WeakChain opens log start 0 a.1 start
  | step {i l p rt s a p'} : WeakChain opens log start i l p → (.first l l (i, s), a) ∈ log →
      Iop.Step opens s rt a p' p.1 p.2.1 p.2.2 → WeakChain opens log start (i + 1) a.1 p'
/-- Ask for the coin, then commit to it. -/
def late {C Lab : Type} : Prog (In C Lab) (Lab × C) :=
  .ask (.inr none) fun b => .ask (.inr (some (b.1, b.1))) fun c => .ask (.inl c.2) fun _ => .stop
/-- With it a false statement is accepted for every oracle, against a bound 3/|C| + 27/(2|Lab|). -/
theorem weak_root_wins {C Lab : Type} [Fintype C] [Inhabited C] (H : In C Lab → Lab × C) :
    let log := (late (C := C)).run tg H []
    let opens := fun root (x : Unit) c => Path log 0 root [] c
    ∃ i l p s o, WeakChain opens log ⟨toy C, toyFmt C Lab, []⟩ i l p ∧ Iop.Ends opens s p.2.2 o p.1 p.2.1 ∧ o.2 := by
  intro log opens
  let b := H (.inr none)
  let c := H (.inr (some (b.1, b.1)))
  refine ⟨1, _, ⟨.read 0 () fun w => .done ((), w = c.2), fun _ => (), [(H (.inl c.2)).1]⟩, (), ((), True), .step (s := ()) (.init (a := b) (by simp [log, b, late, Prog.run, tg]))
    (a := c) (rt := (H (.inl c.2)).1) (by simp [log, b, c, late, Prog.run, tg])
    ⟨_, rfl, rfl⟩, ⟨_, c.2, rfl, .leaf (by simp [log, b, c, late, Prog.run, tg]), ?_⟩, trivial⟩
  simp [Iop.Ends]

/-- A verifier that reads nothing and accepts every claimed value has no list with fewer members than there are
values. -/
theorem accept_all_fails {Pos Col Wit F : Type} [Inhabited Col] [Fintype F] (val : Wit → F) {ℒ : ℕ}
    (h : ℒ < Fintype.card F) (ext : F → List (Pos → Col) → Wit) :
    ¬ KnowsListed ℒ (.commit (.send F fun v => .done (v, True)) : Iop Pos Col (F × Prop)) [] ext
      fun v w => val w = v := fun ⟨𝒯, c, k⟩ => by
  have : (univ : Finset F) ⊆ (𝒯 default).image val := fun v _ =>
    let ⟨a, b⟩ := (k default v).2 trivial; mem_image.2 ⟨_, by simpa using a, b⟩
  have := (card_le_card this).trans (card_image_le.trans (c default))
  rw [card_univ] at this; omega

/-- Without the factor ℒ of Theorem 1(a), joint soundness fails for two tables. -/
theorem no_list_factor_false : ¬ ∀ (π : Proto Bool) (good : Bool → Bool → Prop), (∀ φ, π.RBR (good φ)) →
    π.RBR fun o => ∀ φ, good φ o := fun h => by
  obtain ⟨bad, b1, b2⟩ := h (.coin (1 / 2) Bool .done) (fun φ o => o ≠ φ) fun φ =>
    ⟨fun c => c = φ, by simpa using Pr_eq1 φ, fun c hc => hc⟩
  have : Pr bad = 1 := by
    rw [Pr_congr (F := fun _ => True) fun c => by simpa using by_contra fun n => b2 c n c rfl]; simp [Pr]
  rw [this] at b1; norm_num at b1

/-- Theorem 3 without the seeds ξ_j is false at the parameters of level 1. -/
theorem no_xi_false : ¬ ∀ (B : Type) [Field B] [Fintype B] (Dom : Finset B) (U₀ : Dom → B) (U : Fin 54 → Dom → B),
    Fintype.card B = 2 ^ 64 → #Dom = 475136 →
    Pr (fun χ : Fin 8 → B × B => ¬ ∀ S : Finset Dom,
      Consistent (1072 + 7) U₀ U (fun i => ∑ j, C ((χ j).2 ^ (i : ℕ)) * X ^ (j : ℕ)) S → 25729 ≤ #S →
        ∃ D, Denom 1072 7 S U D) ≤ 1 / 2 ^ 185 := by
  intro h
  obtain ⟨B, F, _, _, _, _, _, hB, -⟩ := fields_exist
  obtain ⟨Dom, -, hn⟩ := exists_subset_card_eq (s := (univ : Finset B)) (n := 475136) (by rw [card_univ, hB]; norm_num)
  have := h B Dom (fun x => -(ev (∑ j : Fin 8, (X : B[X]) ^ (j : ℕ)) x * ev (X ^ 2000 : B[X]) x))
    (fun i x => if i = 0 then ev (X ^ 2000 : B[X]) x else 0) hB hn
  rw [Pr_congr (F := fun _ => True) fun χ => iff_true_intro fun k => ?_] at this
  · simp [Pr] at this; norm_num at this
  obtain ⟨D, P, hP⟩ := k univ ⟨0, degree_zero.trans_lt (WithBot.bot_lt_coe _), fun x _ => by
    rw [sum_eq_single (0 : Fin 54) (fun i _ hi => by simp [hi]) (by simp)]; simp⟩ (by simp [hn])
  have d1 : (D * X ^ 2000).natDegree = D.natDegree + 2000 := natDegree_mul_X_pow 2000 hP.ne
  have d2 := hP.degP 0
  have z := eq_zero_of_ev (S := (univ : Finset Dom)) (P := D * X ^ 2000 - P 0) (deg_sub_lt
    (by rw [deg_lt_iff]; right; have := hP.degD; simp [hn]; omega) (deg_lt_mono d2 (by simp [hn])))
    fun x hx => by simpa [sub_eq_zero] using hP.eq 0 x hx
  rw [← sub_eq_zero.1 z, deg_lt_iff] at d2
  rcases d2 with d | d
  · exact hP.ne (by simpa using d)
  · omega

/-- Product weights on 54 × 16 rows, a linear form and its value. -/
abbrev RowClaim (F : Type) [Field F] := (Fin 54 → F) × ((Fin 4 → Bool) → F) × Dual F F[X] × F

/-- A tower at the parameters of level 1: the level opens a linear claim, and its row is then sent in the clear and
tested at 29 points. -/
theorem tower_built : ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F) (_ : Fintype B) (_ : Fintype F)
    (Dom : Finset B) (lv : OneRow F (Fin 4 → Bool) (Fin 54) (Fin 8 → B × B) Dom 64),
    Fintype.card B = 2 ^ 64 ∧ finrank B F = 3 ∧ #Dom = 475136 ∧
    (lv.μ, lv.t, lv.d, lv.As, lv.ℒ) = (16, 7, 7, 25729, 94) ∧ lv.ε = 1 / 2 ^ 179 ∧ #lv.Z = 2 ^ 192 - 2 ^ 64 ∧
    Tower (fun (c : RowClaim F) (f : Table B (Fin 54 × (Fin 4 → Bool)) 64) =>
        c.2.2.1 (fold (fun j => c.1 j.1 * c.2.1 j.2) fun j => (f j : B[X])) = c.2.2.2)
      ((lv.run .done).onTop (·.st) (fun p G => some (lv.solve (·.1) p G)) fun p =>
        clearLast (1 / 2 ^ 122) (fun x : Fin 29 → Dom => Set.range x)
          (lv.eqs (·.2.1) (fun c => {h | c.2.2.1 h = c.2.2.2}) p) (lv.pass (·.1) p)) := by
  obtain ⟨B, F, _, _, _, _, _, hB, hF⟩ := fields_exist
  obtain ⟨Dom, -, hn⟩ := exists_subset_card_eq (s := (univ : Finset B)) (n := 475136) (by rw [card_univ, hB]; norm_num)
  obtain ⟨lv, a, b, -, c, -⟩ := SeedStatements.seeds_one_row_nopad (F := F) (Dom := Dom) (k := 1024) (H := 64) (r := 7)
    (As := 25729) (ℒ := 94) (εz := 1 / 2 ^ 185) (ε := 1 / 2 ^ 179) (Xb := fun j : Fin 8 => X ^ (j : ℕ))
    (Z := {ζ | ζ ∉ Set.range (algebraMap B F)}) (by simpa using powers_indep (B := B) 8 one_pos)
    (fun j => by rw [natDegree_X_pow]; omega) (by norm_num) (by norm_num) (Function.injective_id (α := Fin 54))
    (split_any B (Fin 4 → Bool) (μ := 16) (by simp) (by norm_num)).some
    (by rw [hF]; norm_num) (by rw [hF, hn]; exact built1.1)
    (by rw [hF, hn, hB]; exact built1.2.trans_eq (by norm_num))
    (by rw [hF]; exact pack_johnson hn (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    rfl (by rw [hF]; norm_num)
    (fun ζ h => ⟨gen_of_prime (hF ▸ Nat.prime_three) (mem_filter.1 h).2, (mem_filter.1 h).2⟩)
    (by rw [card_outside hB hF, hF]; norm_num) (projection_at_infinity B _).choose (solver_exists _ _).some
  refine ⟨B, F, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, Dom, lv, hB, hF, hn, a, b, (congrArg card c).trans (card_outside hB hF),
    LevelStatements.rows_last lv ?_ ?_⟩
  · exact fun _ _ h => h
  simp only [Prod.mk.injEq] at a
  rw [a.2.2.2.1]
  simpa using SeedStatements.built_points1 hn
#print axioms tower_built
#print axioms toy_half
#print axioms no_round_term_false
#print axioms weak_root_wins
#print axioms accept_all_fails
#print axioms no_list_factor_false
#print axioms SeedStatements.built_opening
#print axioms SeedStatements.strata_words
#print axioms PolyMultLevels.LevelStatements.one_row_complete
#print axioms PolyMultLevels.LevelStatements.named_complete
#print axioms PolyMultLevels.LevelStatements.long_names_complete
#print axioms no_xi_false
end SeedParamCount.Witness
