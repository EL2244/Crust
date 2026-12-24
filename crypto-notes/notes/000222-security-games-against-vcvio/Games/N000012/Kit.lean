import KitStatements
import Games.Layer.Quantum
/-! Oracle lemmas of note 000012. An algorithm with dice, measurements and standard queries into one register, read as a quantum program of
note 000005, is a run of the note with the same probabilities. -/
open Sylvanite Sylvanite.Quantum OracleKit DepthBound Matrix Finset Classical
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace Games.N000012.Kit
variable {X Y M C α : Type} [Fintype X] [Fintype Y] [Fintype M] [Fintype α] [AddCommGroup Y] {N T : ℕ}

/-- An algorithm on `M × Y`. The call `a` is the query that sends `(m, y)` to `(m, y + H (a m))`. -/
abbrev Alg (X Y M : Type) [Fintype Y] [Fintype M] := Algorithm (M × Y) (M → X)

/-- A further register, which holds the outcome of an instrument for a moment, and the output at the end. -/
abbrev Flag (N : ℕ) (α : Type) := Option (Fin N ⊕ α)
abbrev Cell (Y M α : Type) (N : ℕ) := (M × Flag N α) × (Fin 1 → Y)

/-- The state `v` under the flag `g`. -/
def emb (g : Flag N α) (v : M × Y → ℂ) (u : Cell Y M α N) : ℂ := if u.1.2 = g then v (u.1.1, u.2 0) else 0

theorem sum_cell {β} [AddCommMonoid β] (f : Cell Y M α N → β) : ∑ u, f u = ∑ g, ∑ x : M × Y, f ((x.1, g), fun _ => x.2) := by
  have e : ∀ u : Cell Y M α N, ((u.1.1, u.1.2), fun _ => u.2 0) = u := fun u => Prod.ext rfl (funext fun j => by rw [Subsingleton.elim j 0])
  rw [← Fintype.sum_prod_type' fun (g : Flag N α) (x : M × Y) => f ((x.1, g), fun _ => x.2)]
  exact Fintype.sum_equiv (⟨fun u => (u.1.2, u.1.1, u.2 0), fun p => ((p.2.1, p.1), fun _ => p.2.2), e, fun _ => rfl⟩ :
    Cell Y M α N ≃ Flag N α × M × Y) _ _ fun u => congrArg f (e u).symm

/-- Exchanges the flags `none` and `g`. -/
def flip (g : Flag N α) : Matrix (Cell Y M α N) (Cell Y M α N) ℂ :=
  of fun u u' => if u' = ((u.1.1, Equiv.swap none g u.1.2), u.2) then 1 else 0

omit [AddCommGroup Y] in
theorem flip_unitary (g : Flag N α) : (flip g : Matrix (Cell Y M α N) _ ℂ)ᴴ * flip g = 1 := by
  ext u u'
  have e : ∀ w w' : Cell Y M α N, w' = ((w.1.1, Equiv.swap none g w.1.2), w.2) ↔ w = ((w'.1.1, Equiv.swap none g w'.1.2), w'.2) :=
    fun w w' => by constructor <;> rintro rfl <;> simp
  rw [mul_apply, sum_eq_single ((u.1.1, Equiv.swap none g u.1.2), u.2) (fun w _ ne => by simp [flip, e w u, ne]) (by simp)]
  simp [flip, one_apply, eq_comm]

theorem flip_emb (g g' : Flag N α) (v : M × Y → ℂ) : flip g *ᵥ emb g' v = emb (Equiv.swap none g g') v := by
  funext u
  rw [mulVec, dotProduct, sum_eq_single ((u.1.1, Equiv.swap none g u.1.2), u.2) (fun w _ ne => by simp [flip, ne]) (by simp)]
  simp [flip, emb, Equiv.swap_apply_eq_iff]

/-- The operator of the outcome that the flag names. -/
def kraus (I : Instr (M × Y)) : Flag N α → Matrix (M × Y) (M × Y) ℂ
  | some (.inl j) => if h : j < I.n then I.K ⟨j, h⟩ else 0
  | _ => 0

/-- The operators of all outcomes, one below the other. -/
def columns (I : Instr (M × Y)) : Matrix (Cell Y M α N) (Cell Y M α N) ℂ := of fun u u' => kraus I u.1.2 (u.1.1, u.2 0) (u'.1.1, u'.2 0)

theorem sum_outcomes {n} (h : n ≤ N) {β} [AddCommMonoid β] (f : Fin n → β) :
    ∑ j : Fin N, (if h : j.1 < n then f ⟨j, h⟩ else 0) = ∑ i, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if h : j < n then f ⟨j, h⟩ else 0), Finset.sum_fin_eq_sum_range]
  exact (sum_subset (range_subset_range.2 h) fun j _ hj => dif_neg (by simpa using hj)).symm

theorem exists_dilation (I : Instr (M × Y)) (h : I.n ≤ N) : ∃ V : Matrix (Cell Y M α N) (Cell Y M α N) ℂ,
    Vᴴ * V = 1 ∧ ∀ u ∈ {u : Cell Y M α N | u.1.2 = none}, ∀ w, V w u = columns I w u := by
  refine exists_unitary _ _ fun u hu u' hu' => ?_
  have := congrFun (congrFun I.sum (u.1.1, u.2 0)) (u'.1.1, u'.2 0)
  rw [Matrix.sum_apply, ← sum_outcomes h] at this
  rw [mul_apply, sum_cell, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [columns, kraus, Matrix.zero_apply, conjTranspose_apply, of_apply, mul_zero, sum_const_zero, zero_add, add_zero]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (this.trans ?_)
  · by_cases c : j.1 < I.n <;> simp [c, mul_apply]
  · simp only [one_apply, Prod.ext_iff, Set.mem_setOf.1 hu, Set.mem_setOf.1 hu', and_true, funext_iff, Fin.forall_fin_one]

/-- A unitary that applies the instrument and writes its outcome into the flag. -/
def dilation (I : Instr (M × Y)) (h : I.n ≤ N) : Matrix (Cell Y M α N) (Cell Y M α N) ℂ := (exists_dilation I h).choose

theorem dilation_unitary (I : Instr (M × Y)) (h : I.n ≤ N) : (dilation (α := α) I h)ᴴ * dilation I h = 1 :=
  (exists_dilation I h).choose_spec.1

theorem dilation_emb (I : Instr (M × Y)) (h : I.n ≤ N) (v : M × Y → ℂ) (u : Cell Y M α N) :
    (dilation I h *ᵥ emb none v) u = (kraus I u.1.2 *ᵥ v) (u.1.1, u.2 0) := by
  rw [mulVec, dotProduct, sum_cell, Fintype.sum_option]
  simp only [emb, if_true, reduceCtorEq, if_false, mul_zero, sum_const_zero, add_zero]
  exact sum_congr rfl fun x _ => by rw [dilation, (exists_dilation I h).choose_spec.2 _ rfl]; rfl

/-- The algorithm as a run, if its instruments have at most `N` outcomes. -/
def back : Alg X Y M α → OracleKit.Prog X Y (M × Flag N α) C 1 T
  | .pure a => .step (.act (fun _ => flip (some (.inr a))) fun _ => by convert flip_unitary (Y := Y) _) fun _ => .stop
  | .unif n k => .step (.coin (Fin (n + 1)) ⟨fun _ => 1 / (n + 1), fun _ => by positivity, by simp; field_simp⟩ (fun _ => ∅) 0 le_rfl
      fun _ => by simp [Dist.pr]) fun i => back (k i)
  | .query (.inl I) k => if h : I.n ≤ N then
      .step (.act (fun _ => dilation I h) fun _ => by convert dilation_unitary I h) fun _ =>
        .step (.read (Flag N α) (·.2.1.2)) fun
          | some (.inl j) => if h : j < I.n then
              .step (.act (fun _ => flip (some (.inl j))) fun _ => by convert flip_unitary (Y := Y) _) fun _ => back (k ⟨j, h⟩) else .stop
          | _ => .stop
      else .stop
  | .query (.inr a) k => .step (.round fun m _ => some (a m.1)) fun b => bif b then back (k ()) else .stop

/-- Every instrument has at most `N` outcomes. -/
def Narrow (N : ℕ) : Alg X Y M α → Prop
  | .pure _ => True
  | .unif _ k => ∀ i, Narrow N (k i)
  | .query (.inl I) k => I.n ≤ N ∧ ∀ i, Narrow N (k i)
  | .query (.inr _) k => Narrow N (k ())

theorem exists_narrow (d : Alg X Y M α) : ∃ N₀, ∀ N ≥ N₀, Narrow N d := by
  induction d with
  | pure a => exact ⟨0, fun _ _ => trivial⟩
  | unif n k ih => choose f h using ih; exact ⟨univ.sup f, fun N hN i => h i N ((le_sup (mem_univ i)).trans hN)⟩
  | query q k ih =>
    rcases q with I | a
    · choose f h using ih
      exact ⟨max I.n (univ.sup fun i : Fin I.n => f i), fun N hN => ⟨(le_max_left ..).trans hN, fun i =>
        h i N (((le_sup (f := fun i : Fin I.n => f i) (mem_univ i)).trans (le_max_right ..)).trans hN)⟩⟩
    · exact ih ()

/-- The weight that counts queries. -/
abbrev queries : Instr (M × Y) ⊕ (M → X) → ℕ := Sum.elim (fun _ => 0) fun _ => 1

theorem all_back {P : Cfg X Y (M × Flag N α) C 1 T → Op X Y (M × Flag N α) C 1 T → Prop} {D : ℕ}
    (act : ∀ c V u, P c (.act V u)) (read : ∀ c f, P c (.read (Flag N α) f))
    (coin : ∀ c n μ Z b b0 le, P c (.coin (Fin (n + 1)) μ Z b b0 le)) (round : ∀ c inp, c.rounds < D → P c (.round inp))
    (d : Alg X Y M α) (q c) (hq : (dice d).Cost queries q) (hc : c.rounds + q ≤ D) : (back d).All P c := by
  induction d generalizing q c with
  | pure a => exact ⟨act .., fun _ => trivial⟩
  | unif n k ih => exact ⟨coin .., fun i => ih i q _ (cost_sample.1 hq i) hc⟩
  | query x k ih =>
    obtain ⟨h1, h2⟩ := cost_query.1 hq
    rcases x with I | a
    · unfold back
      split
      · refine ⟨act .., fun _ => ⟨read .., fun g => ?_⟩⟩
        rcases g with _ | j | _
        · trivial
        · dsimp only
          split
          · exact ⟨act .., fun _ => ih _ q _ (h2 _) hc⟩
          · trivial
        · trivial
      · trivial
    · have h1 : 1 ≤ q := h1
      refine ⟨round _ _ (by omega), fun | true => ih () (q - 1) _ (h2 ()) ?_ | false => trivial⟩
      change c.rounds + 1 + (q - 1) ≤ D
      omega

/-- The matrix of a query. -/
def adds (H : X → Y) (a : M → X) : Matrix (M × Y) (M × Y) ℂ := of fun w w' => if w = (w'.1, w'.2 + H (a w'.1)) then 1 else 0

theorem adds_apply (H : X → Y) (a : M → X) (v : M × Y → ℂ) (w) : (adds H a *ᵥ v) w = v (w.1, w.2 - H (a w.1)) := by
  rw [mulVec, dotProduct, sum_eq_single (w.1, w.2 - H (a w.1))]
  · simp [adds]
  · rintro w' - ne
    rw [adds, of_apply, if_neg, zero_mul]
    rintro rfl; exact ne (by simp)
  · simp

/-- The state `v` with the counter at `t`. -/
def at' (t : Fin (T + 1)) (v : Cell Y M α N → ℂ) (w : St Y (M × Flag N α) 1 T) : ℂ := if w.1 = t then v w.2 else 0

theorem act_at (V : Matrix (Cell Y M α N) (Cell Y M α N) ℂ) (t : Fin (T + 1)) (v) :
    (fun w : St Y (M × Flag N α) 1 T => (V *ᵥ fun u => at' t v (w.1, u)) w.2) = at' t (V *ᵥ v) := by
  funext w; by_cases h : w.1 = t <;> simp [at', h, mulVec, dotProduct]

theorem sum_back {H H' : X → Y} {E : St Y (M × Flag N α) 1 T → Prop} {win : α → Prop} {r : ℕ}
    (hE : ∀ w a, w.2.1.2 = some (.inr a) → w.1 + r ≤ T → (E w ↔ win a)) (d : Alg X Y M α) (hN : Narrow N d) (q) (hq : (dice d).Cost queries q)
    (c : Cfg X Y (M × Flag N α) C 1 T) (t : Fin (T + 1)) (v) (rel : c.rel = ∅) (ht : t + q + r ≤ T) (hψ : c.ψ H H' = at' t (emb none v)) :
    (back d).sum (fun _ _ => 0) (fun c => wt E (c.ψ H H')) c = mass id (adds H) win d v := by
  have zero : wt E 0 = 0 := by simp [wt]
  induction d generalizing q c t v with
  | pure a =>
    simp only [back, Prog.sum, Cfg.next, Op.kraus, hψ, act_at, flip_emb, zero_add, mass, Equiv.swap_apply_left]
    rw [Fintype.sum_unique, wt, Fintype.sum_prod_type, sum_eq_single t (fun s _ ne => by simp [at', ne]) (by simp),
      sum_cell, sum_eq_single (some (.inr a)) (fun g _ ne => by simp [at', emb, ne]) (by simp)]
    rw [sum_congr rfl fun x _ => if_congr (hE _ a rfl (by change t + r ≤ T; omega)) rfl rfl]
    by_cases h : win a <;> simp [h, at', emb]
  | unif n k ih =>
    simp only [back, Prog.sum, zero_add, mass, sum_div]
    refine sum_congr rfl fun i _ => ?_
    refine (ih i (hN i) q (cost_sample.1 hq i) _ t (((√(1 / (n + 1)) : ℝ) : ℂ) • v) (by exact rel) ht ?_).trans ?_
    · simp only [Cfg.next, Op.kraus, hψ]; funext w; simp [at', emb]
    · rw [mass_smul, Real.sq_sqrt (by positivity), one_div, inv_mul_eq_div]
  | query x k ih =>
    obtain ⟨h1, h2⟩ := cost_query.1 hq
    rcases x with I | a
    · have cut_eq : ∀ g : Flag N α, cut (fun w : St Y (M × Flag N α) 1 T => w.2.1.2 = g) (at' t (dilation I hN.1 *ᵥ emb none v)) =
          at' t (emb g (kraus I g *ᵥ v)) := fun g => by
        funext w
        simp only [cut, at', emb, dilation_emb]
        by_cases e : w.2.1.2 = g <;> simp [e]
      have nil : ∀ g : Flag N α, at' t (emb g (0 : M × Y → ℂ)) = 0 := fun g => funext fun w => by simp [at', emb]
      rw [back, dif_pos hN.1, mass, ← sum_outcomes hN.1]
      simp only [Prog.sum, zero_add]
      rw [Fintype.sum_unique]
      change ∑ g : Flag N α, _ = _
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      simp only [Prog.sum, Cfg.next, Op.kraus, hψ, act_at, cut_eq, kraus, zero_mulVec, nil, zero, sum_const_zero, zero_add, add_zero]
      refine sum_congr rfl fun j _ => ?_
      split
      · next hj =>
        simp only [Prog.sum, zero_add]
        rw [Fintype.sum_unique]
        refine ih ⟨j, hj⟩ (hN.2 _) q (h2 _) _ t _ (by exact rel) ht ?_
        simp only [Cfg.next, Op.kraus, hψ, act_at, cut_eq, kraus, dif_pos hj, flip_emb, Equiv.swap_apply_right, id]
      · next hj => simp only [Prog.sum, hψ, act_at, cut_eq, kraus, dif_neg hj, zero_mulVec, nil, zero]
    · have h1 : 1 ≤ q := h1
      have wid1 : ∀ x : X, wid (fun _ : Fin 1 => some x) = 1 := fun x => by simp [wid]
      simp only [back, Prog.sum, zero_add, mass]
      change ∑ b : Bool, _ = _
      rw [Fintype.sum_bool]
      have no : cut (¬ Fits (fun (m : M × Flag N α) (_ : Fin 1) => some (a m.1)) ·) (at' t (emb none v)) = 0 := funext fun w => by
        simp only [cut, Fits, wid1, at', Pi.zero_apply, ite_eq_right_iff]
        rintro h rfl; omega
      simp only [cond, Prog.sum, Cfg.next, Op.kraus, hψ, no, zero, add_zero]
      refine ih () hN (q - 1) (h2 ()) _ ⟨t + 1, by omega⟩ _ (by exact rel) (by change t + 1 + (q - 1) + r ≤ T; omega) ?_
      funext w
      have m : merge ∅ H' H = H := funext fun x => by simp [merge]
      simp only [hψ, rel, m, query, wid1, at', emb, adds_apply, Fin.ext_iff, Option.elim]
      by_cases e : w.1.1 = t + 1
      · simp [e]
      · rw [if_neg e, ite_eq_right_iff]; exact fun _ => if_neg (by omega)

variable [Inhabited M]

/-- The register starts in a basis state; an instrument prepares any other state. -/
def reg (X Y M : Type) [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y] [Inhabited M] : Reg X where
  W := M × Y
  D := univ
  init := ⟨fun w => if w = (default, 0) then 1 else 0, by simp [apply_ite]⟩

instance : Nonempty Y := ⟨0⟩

/-- The algorithm as a quantum program of note 000005. Each query adds the value at an address read from `M` to the register `Y`; there
are no classical calls. -/
def prog (d : Alg X Y M α) : Quantum.Prog (fun _ : X => Y) (reg X Y M) X (fun _ => Y) α :=
  beside (L := id) (fun I => I.sum) (fun a => .query (.inl (.query (Query.std (reg X Y M) (Equiv.refl _)
    (fun m => some ⟨a m, mem_univ _⟩) fun _ y => Equiv.addRight y))) .pure) d

/-- The run that `back` gives has the probabilities of the program, for each oracle `H`. -/
theorem pr_back [Inhabited C] (H H' : X → Y) {E : St Y (M × Flag N α) 1 T → Prop} {win : α → Prop} {r q : ℕ}
    (hE : ∀ w a, w.2.1.2 = some (.inr a) → w.1 + r ≤ T → (E w ↔ win a)) (d : Alg X Y M α) (hN : Narrow N d)
    (hq : (dice d).Cost queries q) (hT : q + r ≤ T) :
    (back (C := C) d).pr H H' (fun _ => E) = (Pr ((den Comp.ask (prog d)).eval H) win).toReal := by
  have := mean_mass (M := reg X Y M) (Ω := Unit) (H := fun _ => H) (O := fun _ => adds H) (L := id) (fun I => I.sum)
    (c := fun a => .query (.inl (.query (Query.std (reg X Y M) (Equiv.refl _) (fun m => some ⟨a m, mem_univ _⟩)
      fun _ y => Equiv.addRight y))) .pure) (fun _ a => Acts.query _ fun w w' => rfl) (fun _ => win) d
  simp only [Ex, tsum_fintype, Fintype.sum_unique, PMF.uniformOfFintype_apply, Fintype.card_unit, Nat.cast_one, inv_one, one_mul,
    div_one] at this
  refine Eq.trans (sum_back hE d hN q hq _ 0 _ rfl (by simpa using hT) (funext fun w => ?_)) this
  simp only [Cfg.start, at', emb, reg, Prod.ext_iff, funext_iff, Fin.forall_fin_one, ← ite_and]
  exact if_congr (by simp; tauto) rfl rfl

theorem depth_back [Inhabited C] (d : Alg X Y M α) {q} (hq : (dice d).Cost queries q) :
    (back d : OracleKit.Prog X Y (M × Flag N α) C 1 T).Depth q :=
  all_back (D := q) (fun _ _ _ => nofun) (fun _ _ => nofun) (fun _ _ _ _ _ _ _ => nofun) (fun _ _ h _ => h) d q _ hq (Nat.zero_add q).le

/-- One-way to hiding for a hidden set: the oracles differ only on a set that holds each point with chance at most `e`, given all that the
algorithm and the right oracle depend on. -/
theorem one_way_to_hiding {Ω Z : Type} [Fintype Ω] [Fintype Z] (μ : OracleKit.Dist Ω) (z : Ω → Z) (d : Z → Alg X Y M α) (HL : Ω → X → Y)
    (HR : Z → X → Y) (S : Ω → Finset X) (agree : ∀ ω, ∀ x ∉ S ω, HL ω x = HR (z ω) x) {e : ℝ} (e0 : 0 ≤ e)
    (hid : ∀ a x, μ.pr (fun ω => z ω = a ∧ x ∈ S ω) ≤ e * μ.pr (z · = a)) {q : ℕ} (hq : ∀ a, (dice (d a)).Cost queries q)
    (win : Ω → α → Prop) :
    |(μ.mean fun ω => (Pr ((den Comp.ask (prog (d (z ω)))).eval (HL ω)) (win ω)).toReal) -
      μ.mean fun ω => (Pr ((den Comp.ask (prog (d (z ω)))).eval (HR (z ω))) (win ω)).toReal| ≤ 2 * q * √e := by
  choose f hf using fun a => exists_narrow (d a)
  have hN := fun a => hf a (univ.sup f) (le_sup (mem_univ a))
  let P : Z → OracleKit.Prog X Y (M × Flag (univ.sup f) α) Unit 1 q := fun a => back (d a)
  obtain ⟨a, b, -⟩ := KitResults.k1 μ (fun ω => P (z ω)) HL (fun ω => HR (z ω)) (fun _ _ => 0) S agree (fun ω => depth_back _ (hq _))
    fun ω _ w => ∃ o, w.2.1.2 = some (.inr o) ∧ win ω o
  have c := KitResults.k1_hidden μ z P HR (fun _ _ => 0) S (fun _ => e) (fun _ => e0) hid
  have m : (μ.mean fun _ => e) = e := by rw [Dist.mean, ← sum_mul, μ.total, one_mul]
  simp only [P, fun H ω => pr_back (C := Unit) (r := 0) (win := win ω) H (fun _ => 0)
    (E := fun w => ∃ o, w.2.1.2 = some (.inr o) ∧ win ω o) (fun w o e _ => by simp [e]) (d (z ω)) (hN _) (hq _) le_rfl] at b
  refine b.trans (a.trans ?_)
  rw [min_self, mul_assoc 2, ← Real.sqrt_mul_self (Nat.cast_nonneg q), ← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (Nat.cast_nonneg q),
    mul_assoc, ← m]
  gcongr

/-- The collision game: the two inputs that `c` returns differ, and their values have one digest. -/
def collides {Dg : Type} (dig : Y → Dg) (c : Comp X (fun _ => Y) (X × X)) : Comp X (fun _ => Y) Bool :=
  c.bind fun o => .query o.1 fun y => .query o.2 fun y' => .pure (decide (o.1 ≠ o.2 ∧ dig y = dig y'))

/-- The collision bound in the quantum random-oracle model of note 000005, for `q` standard queries. -/
theorem collision [Nonempty X] {Dg : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p) (d : Alg X Y M (X × X)) {q : ℕ}
    (hq : (dice d).Cost queries q) :
    (rom (unif _) (collides dig (den Comp.ask (prog d))) true).toReal ≤ 8 / 3 * (q + 2) ^ 3 * p + 4 / Fintype.card Y := by
  obtain ⟨N, hN⟩ := exists_narrow d
  obtain ⟨x⟩ := ‹Nonempty X›
  let out : St Y (M × Flag N (X × X)) 1 (q + 2) → X × X := fun w => (w.2.1.2.bind Sum.getRight?).getD (x, x)
  have b := KitResults.collision_in_oracle (D := q) (fun _ => 0) flat p0 (back d)
    (all_back (D := q) (by simp) (by simp) (by simp) (by simp) d q _ hq (Nat.zero_add q).le)
    (depth_back d hq) 0 out
  simp only [fun H => pr_back (C := Finset (X × Y)) (r := 2) (win := fun o => o.1 ≠ o.2 ∧ dig (H o.1) = dig (H o.2)) H (fun _ => 0)
    (E := fun w => w.1 + 2 ≤ q + 2 ∧ (out w).1 ≠ (out w).2 ∧ dig (H (out w).1) = dig (H (out w).2))
    (fun w a e le => by simp [out, e, le]) d (hN N le_rfl) hq le_rfl] at b
  refine le_trans (le_of_eq ?_) (b.trans (by push_cast; gcongr; exact min_le_right ..))
  have fin : ∀ (p : PMF (X × X)) E, Pr p E ≠ ⊤ := fun p E =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [Pr_eq_Ex]; exact Ex_le_one _ fun _ => by split <;> simp)
  rw [Fintype.expect_eq_sum_div_card, ← ENNReal.toReal_sum fun _ _ => fin _ _, ← ENNReal.toReal_natCast, ← ENNReal.toReal_div]
  simp only [rom_eq_table, table_unif, collides, true_eq_Ex, Ex_bind, eval_bind, Comp.eval, Ex_pure, Pr_eq_Ex, decide_eq_true_eq]
  rw [Ex, tsum_fintype, ENNReal.div_eq_inv_mul, mul_sum]
  congr!
  exact PMF.uniformOfFintype_apply _

end Games.N000012.Kit
