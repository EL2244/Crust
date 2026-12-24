import Vrf.Qrom.Witness.ModesKit
/-! # Controls for the keyed modes

No case shows that the terms for shared outputs or for a point beside a shared home are needed. They serve to keep the
loads at `μ/N`. -/
noncomputable section
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
namespace Vrf.Qrom.Modes.Witness
open Classical Common Vrf.Core Function
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono mean_add
open scoped ENNReal

/-- The bound fails without its root: one test of the key gains. -/
def Root : Prop := ¬ EachMode fun F Q μ N γ _ => F.Each Q (2 * μ / N) fun _ _ _ _ _ gap finds beside =>
  gap ≤ 3 * Q * μ / N + Q ^ 2 * γ + finds _ (F.Crowd (μ + 1)) + finds _ F.Twin + beside
/-- The bound fails for tests that each key passes. Secure covers tests too: they gain where no request is answered. -/
def Tested : Prop := (¬ EachMode fun F Q μ N γ _ => F.Each Q 1 fun q d h b _ gap finds beside =>
    gap ≤ √(8 * μ * work q (max d b) h / N) + 3 * Q * μ / N + Q ^ 2 * γ + finds _ (F.Crowd (μ + 1)) + finds _ F.Twin + beside) ∧
  ¬ EachMode fun F _ _ _ _ _ => F.Secure 0 0 1 1 fun _ => 0
/-- The bound fails without the term in `Q μ/N`: two users with one home may hold one key. -/
def Users : Prop := ¬ EachMode fun F Q μ N γ _ => F.Each Q (2 * μ / N) fun q d h b _ gap finds beside =>
  gap ≤ √(8 * μ * work q (max d b) h / N) + Q ^ 2 * γ + finds _ (F.Crowd (μ + 1)) + finds _ F.Twin + beside
/-- The bound fails without the finder of crowds: with no unkeyed bits, a query tests one key for each request. -/
def Crowds : Prop := ¬ EachMode fun F Q μ N γ _ => F.Each Q (2 * μ / N) fun q d h b _ gap finds beside =>
  gap ≤ √(8 * μ * work q (max d b) h / N) + 3 * Q * μ / N + Q ^ 2 * γ + finds _ F.Twin + beside
/-- The bound for drawn seeds fails without the chance that three users share one: 512 users with one seed and 14-bit keys. -/
def Seeds : Prop := ¬ EachMode fun F Q μ N γ δ => ∀ S, 0 < S →
  F.Secure Q (μ + 1) S (2 * μ / N) fun W => F.value Q μ N γ δ (Q ^ 2 / S) W
/-- Select needs distinct points, and the last calls in its count. -/
def Selects : Prop := let X : Set (Fin 2 → ZMod 16) := {v | v 0 = v 1}
  found blank (fun _ => True) X (.ret fun _ => ()) = 1 ∧ work 0 0 (0 + 2) ^ 2 * Core.mass (unif _) X ≤ 1 / 4 ∧
  found (Hv := ZMod 16) blank Injective Set.univ (.ret (id : Fin 2 → Fin 2)) = 1 ∧ work 0 0 0 = 0
/-- A query in superposition on the permutation meets the premise of Secure. -/
def Superposed : Prop := let p : Player (ZMod 2) Unit Unit Empty Unit none₀ (ZMod 2) :=
    (Wit.deutsch.shadow ()).via fun x => .ask (.fwd () x) .ret
  Counted Ask.oracle Ask.oracle 1 1 1 0 p ∧ Law.Calls (!·.oracle) p 0
/-- Each covers quantum players: one query on a test gains with no classical call and no request. -/
def Gains : Prop := ¬ EachMode fun F Q _ _ _ _ => F.Each Q 1 fun _ _ h b _ gap _ _ => h = 0 → b = 0 → gap < 1
def Needs : Prop := Root ∧ Tested ∧ Users ∧ Crowds ∧ Seeds ∧ Selects ∧ Superposed ∧ Gains

theorem le_toReal {X : ℝ≥0∞} {r : ℝ} (h1 : X ≤ 1) (h : .ofReal r ≤ X) : r ≤ X.toReal :=
  (ENNReal.ofReal_le_iff_le_toReal (h1.trans_lt ENNReal.one_lt_top).ne).1 h
theorem most {β : Type} (p : PMF β) {E : β → Prop} {r : ℝ} (h0 : 0 ≤ r) (h : mean p (fun a => ind (¬ E a)) ≤ .ofReal r) :
    .ofReal (1 - r) ≤ mean p fun a => ind (E a) := by
  rw [ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one, tsub_le_iff_right, ← mean_ind_add_not p E]
  gcongr
theorem lone {t} (x : Fin (t + 2) → Unit) : ¬ Injective x := fun u => absurd (Fintype.card_le_of_injective _ u) (by simp)
theorem alone {Us : Type} [Fintype Us] (home : Us → Unit) (x) : ¬ Beside home x := fun u => u.1 rfl
theorem single {Us Z : Type} {_ : Fintype Us} [Subsingleton Us] (home : Us → Z) (x) : ¬ Beside home x :=
  fun ⟨_, p, hp, _⟩ => (Finset.mem_filter.1 hp).2.1 (Subsingleton.elim _ _)
theorem few {Us Z : Type} [Fintype Us] (h : Fintype.card Us < 3) (home : Us → Z) : ¬ Triple home :=
  fun ⟨_, u, _⟩ => absurd (Fintype.card_le_of_injective _ u) (by simpa using h)
theorem one_seed {β : Type} [Fintype β] [Unique β] (f : β → ℝ) : (∑ w, f w) / Fintype.card β = f default := by simp
section
variable (B C : Type) [Fintype B] [AddCommGroup B] [Fintype C] [AddCommGroup C]
/-- The Ascon mode with no unkeyed bits. -/
abbrev slide : Mode (One B) B B := ascon () (.id B) (.id B) injective_id injective_id
theorem slide_apart : (slide B).Apart 0 := .inl fun v => add_left_surjective v
/-- The Ascon mode with the unkeyed part C. -/
abbrev wide : Mode (One (B × C)) B (B × C) := ascon () (.inl B C) (.inl B C) (Prod.mk_left_injective 0) (Prod.mk_left_injective 0)
/-- Two logged answers agree. -/
def agree {B S α : Type} (r : α × S × Keyed.Log (One B) S) : Prop := ¬ (r.2.2.map fun e => show B from e.2).Nodup
theorem distinct (n : ℕ) {k : ℕ} (hk : 0 < k) (hr : k * (Fintype.card B).descFactorial n ≤ Fintype.card B ^ n) :
    mean (unif (Fin n → B)) (fun s => ind (¬ ¬ Injective s)) ≤ .ofReal (1 / k) := by
  refine (mean_unif_set {s : Fin n → B | ¬ ¬ Injective s} ((Fintype.card B).descFactorial n) ?_).trans ?_
  · have := Fintype.card_embedding_eq (α := Fin n) (β := B)
    rw [Fintype.card_fin] at this
    rw [← this, ← ENat.card_eq_coe_fintype_card, Set.encard]
    simp only [not_not]
    exact (ENat.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)).le
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
    refine ENNReal.ofReal_le_ofReal ((div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hk)).2 ?_)
    rw [Fintype.card_fun, Fintype.card_fin, mul_comm, one_mul]
    exact_mod_cast hr
/-- All users ask at one point, and the event is that two answers agree. -/
theorem share (n : ℕ) {k : ℕ} (hk : 0 < k) (hr : k * (Fintype.card B).descFactorial n ≤ Fintype.card B ^ n) :
    let c b := chance (wide B C) (fun _ _ => ()) blank n (fun _ => ()) b (sweep (fun i : Fin n => (i, ())) Fin.elim0) agree
    1 - 1 / k - n ^ 2 / Fintype.card (B × C) ≤ |c true - c false| := by
  intro c
  have go : ¬ Refused (Hv := B × C) n (fun _ => ()) (fun i : Fin n => (i, ())) [] := by
    rw [Refused, List.map_nil, List.nil_append, List.pairwise_ofFn]
    exact fun u => u.elim (by simp) fun v => v fun _ _ l => .inr ⟨l.ne, rfl, rfl⟩
  obtain ⟨π, e⟩ := sweep_chance (wide B C) go Fin.elim0 true agree
  obtain ⟨π', e'⟩ := sweep_chance (wide B C) go Fin.elim0 false agree
  simp only [agree, List.map_ofFn, List.nodup_ofFn, if_true, Common.mean_pure, Bool.false_eq_true, if_false] at e e'
  refine le_trans (sub_le_sub ((le_toReal ?_ ?_).trans e.ge) (e'.le.trans ?_)) (le_abs_self _)
  · exact mean_le _ fun _ _ => mean_le _ fun _ _ => mean_ind_le_one _ _
  · refine (most _ (E := fun s : Fin n → B => ¬ Injective s) (by positivity) ?_).trans (mean_mono _ fun s _ => le_mean _ fun P _ =>
      le_mean _ fun v hv => ind_mono fun u w => u fun i j ij => w ?_)
    · convert distinct B n hk hr
    · have := Option.some.inj ((hashes_tab blank _ _ v hv i).symm.trans (hashes_tab blank _ _ v hv j))
      simp only [comp, ij]; rw [this]
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => ?_)
    have p : mean (unif (Fin n → B × C)) (fun w => (pairs w).card) ≤ (Fintype.card (Fin n) : ℝ≥0∞) ^ 2 / Fintype.card (B × C) := by
      convert pairs_le (Us := Fin n) (.refl (B × C)); rfl
    refine le_trans (mean_mono _ fun y _ => ?_) (p.trans (le_of_eq ?_))
    · show ind (¬ Injective y) ≤ _
      by_cases u : Injective y
      · exact (ind_neg (not_not.2 u)).le.trans zero_le
      · obtain ⟨i, j, a, b⟩ : ∃ i j, y i = y j ∧ i ≠ j := by simpa [Injective] using u
        exact (ind_le_one _).trans (by exact_mod_cast Finset.card_pos.2 ⟨(i, j), by simpa [pairs] using ⟨b, a⟩⟩)
    · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_pow (by positivity)]; simp
/-- One test, which the keys in E pass. -/
theorem tried {Us : Type} [Fintype Us] (E : (Us → B) → Prop) (Q home b) : chance (Z := Unit) (U := fun _ : Unit => Prop) (slide B)
    (fun o _ => ∃ s, o = some s ∧ E s) blank Q home b (.ask (.test ()) .ret) (·.1) = if b then Core.mass (unif _) {s | E s} else 0 := by
  unfold chance Keyed.chance Core.mass Keyed.game
  simp only [← mean_ind, mean_world, mean_lawWith_sample_seq]
  have e (b P s) : mean (lawWith (ro (laws (Z := Unit) (Hv := B) blank)) ((Prod.fst <$> (Prog.ask (Ask.test ()) .ret).serve (front (slide B) Q home) []).serve
      (Keyed.host (U := fun _ : Unit => Prop) (fun o _ => ∃ s, o = some s ∧ E s) b P s) [] >>= fun r => pure (r.1, s, r.2)) fun _ => none)
      (fun r => ind r.1.1) = ind (∃ s', (if b then some s else none) = some s' ∧ E s') := mean_pure _ _
  simp only [e, mean_const]
  cases b <;> simp
end
theorem passes {S : Type} {_ : Fintype S} {_ : Nonempty S} (E : S → Prop) :
    Core.mass (unif S) {s | (∃ s', some s = some s' ∧ E s') ≠ ∃ s', none = some s' ∧ E s'} = Core.mass (unif S) {s | E s} := by simp
section
variable (B : Type) [Fintype B] [AddCommGroup B] (hB : Fintype.card B = 64)
include hB
theorem zero_key {_ : Fintype (Unit → B)} : Core.mass (unif (Unit → B)) {s | s = 0} = 1 / 64 := by
  rw [Core.mass, ← mean_ind, mean_ind_eq, unif_apply, Fintype.card_congr (Equiv.funUnique ..), hB]; simp
omit hB in
theorem once {Us : Type} : Law.Calls Ask.oracle (.ask (.test ()) .ret : Player B B Us Unit Unit (fun _ => Prop) Prop) 1 :=
  ⟨le_rfl, fun _ => trivial⟩
theorem root_of : Root := fun h => by
  obtain ⟨A, a, e⟩ := plays _ (once B (Us := Unit))
  have := h _ _ _ _ (slide B) 0 2 0 1 le_rfl le_rfl (slide_apart _) (fun _ => mass_le_one _ _) _ _ _ _ _ _ none₀ (fun _ => ())
    (fun o _ => ∃ s, o = some s ∧ s = 0) blank _ A 0 0 1 0 (·.1) (few (by simp) _)
    (fun _ => by rw [passes, zero_key B hB, hB]; norm_num) a e ⟨le_rfl, fun _ => trivial⟩
  simp only [tried B (· = 0), zero_key B hB, found_zero _ lone, found_zero _ (alone _)] at this
  norm_num at this
theorem tested_of : Tested := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨A, a, e⟩ := plays _ (once B (Us := Unit))
    have := h _ _ _ _ (slide B) 0 2 0 1 le_rfl le_rfl (slide_apart _) (fun _ => mass_le_one _ _) _ _ _ _ _ _ none₀ (fun _ => ())
      (fun o _ => ∃ s, o = some s ∧ True) blank _ A 0 0 1 0 (·.1) (few (by simp) _) (fun _ => mass_le_one _ _) a e ⟨le_rfl, fun _ => trivial⟩
    simp only [tried B fun _ => True, found_zero _ lone, found_zero _ (alone _), hB] at this
    have r : √(8 * (2 : ℕ) * work (0 : ℕ) (max (0 : ℕ) (0 : ℕ)) (1 : ℕ) / (64 : ℕ)) < 1 :=
      (Real.sqrt_lt' one_pos).2 (by norm_num [work])
    generalize √_ = x at this r
    norm_num [Core.mass] at this
    linarith
  · have := h _ _ _ _ (slide B) 0 2 0 1 le_rfl le_rfl (slide_apart _) (fun _ => mass_le_one _ _) Empty Unit _ _ _ _ _ none₀ (.refl _)
      (fun o _ => ∃ s, o = some s ∧ True) blank _ 0 0 1 0 (·.1) (by simp) (by simp) (fun _ => mass_le_one _ _)
      fun _ => ⟨(Counted.classical (once B)).mono zero_le_one le_rfl le_rfl le_rfl, le_rfl, fun _ => trivial⟩
    simp only [tried B fun _ => True, one_seed] at this
    norm_num [Core.mass] at this
end
theorem users : Users := fun h => by
  obtain ⟨A, a, e⟩ := plays _ (sweep_calls (Hv := ZMod 2 × ZMod 16) (fun i : Fin 2 => (i, ())) (Fin.elim0 : _ → ZMod 2 × ZMod 16)).1
  have := (share (ZMod 2) (ZMod 16) 2 (k := 2) two_pos (by norm_num)).trans
    (h _ _ _ _ (wide (ZMod 2) (ZMod 16)) 2 2 _ 1 le_rfl (by positivity) (ascon_apart ..) (fun _ => mass_le_one _ _) _ _ _ _ _ _ none₀
      (fun _ => ()) _ blank _ A 0 0 0 1 _ (few (by simp) _) nofun a e (sweep_calls ..).2)
  simp only [found_zero _ lone, found_zero _ (alone _)] at this
  norm_num [work] at this
theorem birthday : 100 * Nat.descFactorial (2 ^ 14) 512 ≤ (2 ^ 14) ^ 512 := by decide +kernel
theorem seeds_of (B C : Type) [Fintype B] [AddCommGroup B] [Fintype C] [AddCommGroup C] (hB : Fintype.card B = 2 ^ 14)
    (hC : Fintype.card C = 2 ^ 64) (n : ℕ) (hn : n = 512) : Seeds := fun h => by
  have g := share B C n (k := 100) (by norm_num) (by rewrite [hB, hn]; exact birthday)
  have := h _ _ _ _ (wide B C) n 2 _ _ le_rfl (by positivity) (ascon_apart ..) (ascon_close _ _ _ _ _) 1 one_pos (Fin n) Unit _ Unit _ _ none₀ none₀
    (.refl _) (fun _ _ => ()) blank (fun _ => sweep (fun i => (i, ())) Fin.elim0) 0 0 0 1
    (agree) (by simp) (by simp) nofun
    fun _ => ⟨(Counted.classical (sweep_calls ..).1).mono zero_le_one le_rfl le_rfl le_rfl, (sweep_calls ..).2⟩
  simp only [one_seed, show ∀ f : Fin n → Unit, Embedding.refl Unit ∘ f = fun _ => () from fun _ => rfl] at this
  replace this := le_trans g this
  clear g h
  have c := ascon_crowd (M := One (B × C)) () (.inl B C) (.inl B C) (Prod.mk_left_injective 0) (Prod.mk_left_injective 0) 2
  have t := ascon_twin (M := One (B × C)) () (.inl B C) (.inl B C) (Prod.mk_left_injective 0) (Prod.mk_left_injective 0)
  have w : work (0 : ℕ) (max (0 : ℕ) (1 : ℕ)) ((0 : ℕ) + n + (2 + 1 : ℕ)) = 515 := by norm_num [work, hn]
  have r : √(8 * (2 : ℕ) * 515 / (2 ^ 14 : ℕ)) < 71 / 100 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [Mode.value, w] at this
  generalize Core.mass _ (Mode.Crowd _ (2 + 1)) = x, Core.mass _ (Mode.Twin _) = y at this c t
  simp only [One, Fintype.card_prod, hB, hC, hn] at this c t
  norm_num at this c t r
  linarith
theorem crowds_of (B : Type) [Fintype B] [AddCommGroup B] (hB : Fintype.card B = 2 ^ 20) (n m : ℕ) [NeZero n] (hn : n = 256) (hm : m = 16384) :
    Crowds := fun h => by
  obtain ⟨a⟩ : Nonempty (Fin m ↪ B) := Function.Embedding.nonempty_of_card_le (by simp [hB, hm])
  obtain ⟨A, ca, e⟩ := plays _ (sweep_calls (Hv := B) (fun i : Fin n => ((), i)) a).1
  let V (r : (Fin m → B) × (Unit → B) × Keyed.Log (One B) (Unit → B)) :=
    ∃ e ∈ r.2.2, ∃ j, a j = e.1.z r.2.1 ∧ (e.2 : B) = r.1 j + e.1.lam r.2.1
  have := h _ _ _ _ (slide B) n 2 0 1 le_rfl le_rfl (slide_apart _) (fun _ => mass_le_one _ _) _ _ _ _ _ _ none₀
    (fun _ => 0) (fun _ _ => ()) blank _ A 0 0 m 1 V (few (by simp) _) nofun ca e (sweep_calls ..).2
  have go : ¬ Refused (Hv := B) n (fun _ => 0) (fun i : Fin n => ((), i)) [] := by
    rw [Refused, List.map_nil, List.nil_append, List.pairwise_ofFn]
    exact fun u => u.elim (by simp) fun v => v fun _ _ l => .inl l.ne
  obtain ⟨π, e1⟩ := sweep_chance (slide B) go a true V
  obtain ⟨π', e2⟩ := sweep_chance (slide B) go a false V
  simp only [if_true, Common.mean_pure, Bool.false_eq_true, if_false] at e1 e2
  have real := e1.symm ▸ le_toReal (r := 1 - 1 / 10) (mean_le _ fun _ _ => mean_le _ fun _ _ => mean_ind_le_one _ _)
    (le_mean _ fun s _ => le_mean _ fun P _ => by
      refine le_trans ?_ (mean_mono _ (g := fun v => ind (¬ ∀ i, v.1 i ∈ {u | ∀ j, a j ≠ u + s ()})) fun v _ => ind_mono fun u => ?_)
      · rw [hashes_fresh (fun _ _ u => u) (fun v => ind (¬ ∀ i, v i ∈ {u | ∀ j, a j ≠ u + s ()})) _ fun _ => rfl]
        refine most _ (by norm_num) ?_
        simp only [not_not]
        refine (all_le _ ((mean_unif_set _ (2 ^ 20 - 16384) ?_).trans (le_of_eq (b := .ofReal (63 / 64)) ?_)) _).trans ?_
        · refine (Set.encard_le_encard (t := (Finset.univ.image (a · - s ()))ᶜ) fun u hu => ?_).trans ?_
          · simpa [sub_eq_iff_eq_add] using hu
          · rw [← Finset.coe_compl, Set.encard_coe_eq_coe_finsetCard, Finset.card_compl,
              Finset.card_image_of_injective (f := (a · - s ())) _ (sub_left_injective.comp a.injective), hB]; simp [hm]
        · rw [hB, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        · rw [← ENNReal.ofReal_pow (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num [hn])
      · obtain ⟨i, j, u⟩ : ∃ i j, a j = v.1 i + s () := by simpa using u
        exact ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, j, u, congrArg (fun x => P () x + s ()) u.symm⟩)
  have ideal := e2.symm ▸ ENNReal.toReal_le_of_le_ofReal (b := 256 / 2 ^ 20) (by positivity)
    (mean_le _ fun s _ => mean_le _ fun P _ => mean_le _ fun v _ => by
      refine le_trans (mean_ind_mono _ (E' := fun y => ∃ i ∈ Finset.univ, y i = P () (v.1 i + s ()) + s ()) fun y _ ⟨x, hx, j, u, w⟩ => ?_)
        ((mean_ind_exists_le _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 ^ 20 : ℝ≥0∞)⁻¹ fun i _ => ?_).trans (le_of_eq ?_)))
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact ⟨i, Finset.mem_univ _, w.trans (congrArg (fun x => P () x + s ()) u)⟩
      · rw [unif_update i]; simp only [update_self, mean_const, mean_ind_eq, unif_apply, hB]; norm_num
      · rw [ENNReal.ofReal_div_of_pos (by norm_num), div_eq_mul_inv]; simp [hn])
  have twin := found_equal (Z := Fin n) (X := (slide B).Twin) (fun v ⟨k, u⟩ => add_right_cancel (sigma_eq (M := One B) (k := ()) u))
    ((finder (slide B) (fun _ _ => ()) n (fun _ : Unit => 0) Injective (slide B).Twin A).shadow ())
  have r : √(8 * (2 : ℕ) * work (0 : ℕ) (max (0 : ℕ) (1 : ℕ)) m / (2 ^ 20 : ℕ)) ≤ 1 / 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num [work, hm]⟩
  dsimp only at this
  rw [found_zero _ (single _), hB] at this
  rw [hB] at twin
  have := ((sub_le_sub real ideal).trans (le_abs_self _)).trans (this.trans (add_le_add_left (add_le_add (add_le_add_left (add_le_add_left r _) _) twin) _))
  norm_num [hn] at this
theorem selects : Selects := by
  have one {Z : Type} (ok : (Fin 2 → Z) → Prop) (X : Set (Fin 2 → ZMod 16)) (x) (u : ok x)
      (h : ∀ v : Fin 2 → ZMod 16, (x 0 = x 1 → v 0 = v 1) → v ∈ X) : found blank ok X (.ret x) = 1 := by
    rw [found, Env.Pr, ← mean_ind_true, mean_world]
    refine (congrArg _ ((mean_lawWith_seq _ _ (hashes x) _ _).trans ((mean_congr _ fun v hv => ?_).trans (mean_const _ 1)))).trans
      ENNReal.toReal_one
    refine (mean_pure _ _).trans (ind_pos ⟨u, h _ fun e => ?_⟩)
    exact Option.some.inj ((hashes_tab blank _ _ v hv 0).symm.trans (e ▸ hashes_tab blank _ _ v hv 1))
  refine ⟨one _ _ _ trivial fun _ u => u rfl, ?_, one _ _ _ injective_id fun _ _ => trivial, by simp [work]⟩
  have := tuples_le (n := 1) (k := 1) {v : Fin 2 → ZMod 16 | v 0 = v 1} (fun u => {u}) (fun _ => by simp) fun v u i => by
    rw [Subsingleton.elim i 0]; exact u.symm
  norm_num [work] at this ⊢
  linarith
theorem superposed : Superposed := by
  refine ⟨Qrom.Witness.countedClaim.1.1.via (k := 1) fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩, ?_⟩
  generalize Wit.deutsch.shadow () = p
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem gains : Gains := fun h => by
  let asks {α} (p : Prog (Fin 2) (fun _ => ZMod 2) α) : Player (ZMod 2) (ZMod 2) Unit (Fin 2) Unit (fun _ => ZMod 2) α :=
    p.via fun x => .ask (.test x) .ret
  let test (o : Option (Unit → ZMod 2)) (x : Fin 2) : ZMod 2 := if o.isSome then x else 0
  obtain ⟨A, m, e⟩ : Counted Ask.oracle Ask.oracle 1 1 1 0 (asks (Wit.deutsch.shadow ())) :=
    Qrom.Witness.countedClaim.1.1.via (k := 1) fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩
  have free {α} (p : Prog (Fin 2) (fun _ => ZMod 2) α) : Law.Calls (!·.oracle) (asks p) 0 := by
    induction p with
    | ret a => trivial
    | draw p k ih => exact fun b _ => ih b
    | ask x k ih => exact ⟨le_rfl, ih⟩
  have run (b P s t) (p : Prog (Fin 2) (fun _ => ZMod 2) (ZMod 2)) : mean (lawWith (ro (laws (Z := Unit) (Hv := ZMod 2) blank))
      ((Prod.fst <$> (asks p).serve (front (slide (ZMod 2)) 0 fun _ => ()) []).serve (Keyed.host test b P s) [] >>=
        fun r => pure (r.1, s, r.2)) t) (fun r => ind (r.1.1 = 1)) =
      mean (fixed (test (if b then some s else none)) p) fun r => ind (r = 1) := by
    induction p with
    | ret a => exact (mean_pure _ _).trans (mean_pure _ fun r => ind (r = 1)).symm
    | draw p k ih => exact (mean_bind _ _ _).trans ((mean_congr _ fun a _ => ih a).trans (mean_bind _ _ _).symm)
    | ask x k ih => exact ih _
  have := h _ _ _ _ (slide (ZMod 2)) 0 2 0 1 le_rfl le_rfl (slide_apart _) (fun _ => mass_le_one _ _) _ _ _ _ _ _ none₀ (fun _ => ())
    test blank _ A 1 1 0 0 (·.1 = 1) (few (by simp) _) (fun _ => mass_le_one _ _)
    ⟨m.1, fun i => (m.2 i).mono (fun _ => plain_of_reads) le_rfl le_rfl le_rfl⟩ e (free _) rfl rfl
  unfold chance Keyed.chance Core.mass Keyed.game at this
  simp only [← mean_ind, mean_world, mean_lawWith_sample_seq, run, LiftWitness.deutsch_fixed, Common.mean_pure, mean_const] at this
  have a : test (some 0) 0 + test (some 0) 1 = 1 := rfl
  have b : ¬ test none 0 + test none 1 = 1 := by decide
  simp only [if_true, Bool.false_eq_true, if_false, show ∀ s, test (some s) = test (some 0) from fun _ => rfl, a, ind_neg b, mean_const] at this
  simp at this
theorem needs : Needs := ⟨root_of (Bits 6) (by simp), tested_of (Bits 6) (by simp), users, crowds_of (Bits 20) (by simp) _ _ rfl rfl, seeds_of (Bits 14) (Bits 64) (by simp) (by simp) _ rfl,
  selects, superposed, gains⟩
end Vrf.Qrom.Modes.Witness
