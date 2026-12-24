import TowerOpeningStatements
/-! The hypotheses of tower_rbr_hashed hold at full size, with a format that parses every message and grinds
exactly the bits that it is given; a verifier that accepts everything fails the definitions of knowledge. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests.LiveFormat
open PolyMultLevels
variable {Pos Col O O' Str Ans : Type}

/-- Finite messages, nonempty challenges. -/
def Small : Iop Pos Col O → Prop
  | .done _ => True
  | .send M next => Finite M ∧ ∀ m, Small (next m)
  | @Iop.coin _ _ _ _ Ch _ next => Nonempty Ch ∧ ∀ c, Small (next c)
  | .commit next => Small next
  | .read _ _ next => ∀ c, Small (next c)

/-- Finite messages, and K answers split evenly among the challenges after grinding. -/
def Fine (g : ℝ≥0 → ℕ) (K : ℕ) : Iop Pos Col O → Prop
  | .done _ => True
  | .send M next => Finite M ∧ ∀ m, Fine g K (next m)
  | @Iop.coin _ _ _ e Ch _ next => 2 ^ g e * Fintype.card Ch ∣ K ∧ ∀ c, Fine g K (next c)
  | .commit next => Fine g K next
  | .read _ _ next => ∀ c, Fine g K (next c)

/-- Every run of messages up to a challenge is parsed from some string of S, and an answer decodes to each
challenge with probability exactly 2^-(g e) / |challenges|. -/
def Live [Fintype Ans] (g : ℝ≥0 → ℕ) : Set Str → (ι : Iop Pos Col O) → ι.Format Str Ans → Prop
  | S, .done _, _ => S.Nonempty
  | S, .send _ next, f => ∀ m, Live g {s ∈ S | f.1 s = some m} (next m) (f.2 m)
  | S, @Iop.coin _ _ _ e Ch _ next, f => S.Nonempty ∧
      (∀ c, Pr (fun a => f.1 a = some c) = 1 / 2 ^ g e / Fintype.card Ch) ∧ ∀ c, Live g Set.univ (next c) (f.2 c)
  | S, .commit next, f => Live g S next f
  | S, .read _ _ next, f => ∀ c, Live g S (next c) (f c)

variable {g : ℝ≥0 → ℕ}
lemma Live.grinds [Fintype Ans] {ι : Iop Pos Col O} : ∀ {S : Set Str} {f}, Live (Ans := Ans) g S ι f → Grinds g ι f := by
  induction ι with
  | done => exact fun _ => trivial
  | send _ _ ih => exact fun h m => ih m (h m)
  | coin _ _ _ ih => exact fun h => ⟨fun c => (h.2.1 c).le, fun c => ih c (h.2.2 c)⟩
  | commit _ ih => exact fun h => ih h
  | read _ _ _ ih => exact fun h c => ih c (h c)

lemma Fine.mono {K K' : ℕ} (d : K ∣ K') {ι : Iop Pos Col O} : Fine g K ι → Fine g K' ι := by
  induction ι with
  | done => exact id
  | send _ _ ih => exact fun h => ⟨h.1, fun m => ih m (h.2 m)⟩
  | coin _ _ _ ih => exact fun h => ⟨h.1.trans d, fun c => ih c (h.2 c)⟩
  | commit _ ih => exact ih
  | read _ _ _ ih => exact fun h c => ih c (h c)

lemma fam {α : Type} [Finite α] {n : α → Iop Pos Col O} (h : ∀ a, ∃ K, 0 < K ∧ Fine g K (n a)) :
    ∃ K, 0 < K ∧ ∀ a, Fine g K (n a) := by
  have := Fintype.ofFinite α
  choose K k1 k2 using h
  exact ⟨∏ a, K a, prod_pos fun a _ => k1 a, fun a => (k2 a).mono (dvd_prod_of_mem _ (mem_univ a))⟩

lemma Small.fine [Finite Col] {ι : Iop Pos Col O} : Small ι → ∃ K, 0 < K ∧ Fine g K ι := by
  induction ι with
  | done => exact fun _ => ⟨1, one_pos, trivial⟩
  | send _ _ ih => exact fun h => have := h.1; (fam fun m => ih m (h.2 m)).imp fun K k => ⟨k.1, h.1, k.2⟩
  | coin e Ch _ ih =>
    intro h
    have := h.1
    obtain ⟨K, k1, k2⟩ := fam fun c => ih c (h.2 c)
    exact ⟨2 ^ g e * Fintype.card Ch * K, Nat.mul_pos (Nat.mul_pos (by positivity) Fintype.card_pos) k1,
      Dvd.intro _ rfl, fun c => (k2 c).mono (Dvd.intro_left _ rfl)⟩
  | commit _ ih => exact ih
  | read _ _ _ ih => exact fun h => fam fun c => ih c (h c)

/-- Sets of strings that constrain only the first d places. -/
def Cyl (d : ℕ) (S : Set (ℕ → ℕ)) : Prop := S.Nonempty ∧ ∀ s ∈ S, ∀ s', (∀ i < d, s' i = s i) → s' ∈ S

lemma Fine.live [Fintype Ans] [Nonempty Ans] {ι : Iop Pos Col O} : Fine g (Fintype.card Ans) ι →
    ∀ d, ∃ f : ι.Format (ℕ → ℕ) Ans, ∀ S, Cyl d S → Live g S ι f := by
  induction ι with
  | done => exact fun _ _ => ⟨(), fun S h => h.1⟩
  | send M _ ih =>
    intro h d
    have := h.1
    obtain ⟨enc, he⟩ := exists_injective_nat M
    choose f hf using fun m => ih m (h.2 m) (d + 1)
    refine ⟨(fun s => Function.partialInv enc (s d), f), fun S ⟨⟨s, hs⟩, cl⟩ m => hf m _ ⟨⟨Function.update s d (enc m),
      cl s hs _ fun i hi => Function.update_of_ne hi.ne _ _, ?_⟩, fun s hs s' e =>
        ⟨cl s hs.1 s' fun i hi => e i (by omega), ?_⟩⟩⟩
    · simp only [Function.update_self]; exact Function.partialInv_left he m
    · simp only [e d (by omega)]; exact hs.2
  | coin e Ch _ ih =>
    intro ⟨⟨r, hr⟩, h⟩ d
    choose f hf using fun c => ih c (h c) 0
    let q : Ans ≃ (Fin (2 ^ g e) × Ch) × Fin r := Fintype.equivOfCardEq (by simp [hr])
    refine ⟨(fun a => if (q a).1.1 = 0 then some (q a).1.2 else none, f), fun S hS => ⟨hS.1, fun c => ?_,
      fun c => hf c _ ⟨Set.univ_nonempty, fun _ _ _ _ => trivial⟩⟩⟩
    have c1 : #{a | (if (q a).1.1 = 0 then some (q a).1.2 else none) = some c} = r := by
      rw [card_equiv (t := {(0, c)} ×ˢ univ) q fun a => by simp [Prod.ext_iff, eq_comm]]; simp
    have p : 0 < Fintype.card Ans := Fintype.card_pos
    have r0 : (r : ℝ) ≠ 0 := by rintro h0; rw [hr, Nat.cast_eq_zero.1 h0] at p; simp at p
    have : Nonempty Ch := ⟨c⟩
    have c0 : (Fintype.card Ch : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Pr]
    rw [hr]; push_cast; field_simp
    exact congrArg _ (by convert c1)
  | commit _ ih => exact ih
  | read _ _ _ ih =>
    intro h d
    choose f hf using fun c => ih c (h c) d
    exact ⟨f, fun S hS c => hf c S hS⟩

theorem live_exists [Finite Col] (Lab : Type) [Fintype Lab] [Nonempty Lab] {ι : Iop Pos Col O} (h : Small ι) :
    ∃ (K : ℕ) (f : ι.Format (ℕ → ℕ) (Lab × Fin K)), Live g Set.univ ι f := by
  obtain ⟨K, k1, k2⟩ := h.fine (g := g)
  have : Nonempty (Fin K) := ⟨⟨0, k1⟩⟩
  obtain ⟨f, hf⟩ := Fine.live (Ans := Lab × Fin K) (k2.mono (by simp)) 0
  exact ⟨K, f, hf _ ⟨Set.univ_nonempty, fun _ _ _ _ => trivial⟩⟩

lemma small_bind {ι : Iop Pos Col O} {f : O → Iop Pos Col O'} (hf : ∀ o, Small (f o)) : Small ι → Small (ι.bind f) := by
  induction ι with
  | done o => exact fun _ => hf o
  | send _ _ ih => exact fun h => ⟨h.1, fun m => ih m (h.2 m)⟩
  | coin _ _ _ ih => exact fun h => ⟨h.1, fun c => ih c (h.2 c)⟩
  | commit _ ih => exact ih
  | read _ _ _ ih => exact fun h c => ih c (h c)

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]
section
variable {V : Type} [AddCommGroup V] [Module F V] {τ L : ℕ} {e ε : ℝ≥0}
def ISmall : {h : ℕ} → Inner F V τ h → Prop
  | _, .done .. => True
  | _, .send M next => Finite M ∧ ∀ m, ISmall (next m)
  | _, @Inner.coin _ _ _ _ _ _ _ _ Ch _ next => Nonempty Ch ∧ ∀ c, ISmall (next c)
  | _, .fold _ _ next => ∀ y, ISmall (next y)

lemma small_run {h : ℕ} (π : Inner F V τ h) : ∀ z v, ISmall π → Small (Iop.lift (π.run ε z v) : Iop Pos Col _) := by
  induction π with
  | done => exact fun _ _ _ => trivial
  | send _ _ ih => exact fun z v h => ⟨h.1, fun m => ih m z v (h.2 m)⟩
  | coin _ _ _ ih => exact fun z v h => ⟨h.1, fun c => ih c z v (h.2 c)⟩
  | fold _ _ _ ih =>
    refine fun z v h => ⟨inferInstance, fun y => ?_⟩
    dsimp only
    rw [lift_bind]
    exact small_bind (fun _ => trivial) (ih y _ _ (h y))

omit [Fintype F] in
lemma ismall_times {h : ℕ} (π : Inner F V τ h) : ISmall π → ISmall (π.times L) := by
  induction π with
  | done => exact id
  | send _ _ ih => exact fun h => ⟨h.1, fun m => ih m (h.2 m)⟩
  | coin _ _ _ ih => exact fun h => ⟨h.1, fun c => ih c (h.2 c)⟩
  | fold _ _ _ ih => exact fun h c => ih c (h c)

lemma ismall_rounds {lag : Bool} {n : ℕ} : ∀ (h : ℕ) (w : Dual F (Tab h V)) cl,
    ISmall (Inner.rounds (τ := τ) lag e n h w cl)
  | 0, _, _ => trivial
  | h + 1, _, _ => ⟨inferInstance, fun _ => ⟨inferInstance, fun _ _ => ismall_rounds h _ _⟩⟩
end

variable [Inhabited Col]
lemma small_read (j : ℕ) : ∀ xs : List Pos, Small (Iop.readAll (Col := Col) j xs)
  | [] => trivial
  | _ :: xs => fun _ => small_bind (fun _ => trivial) (small_read j xs)

lemma built_ne {lv : Level B F} {lag c : Bool} {x : Row} (h : lv.Built lag c x) : Nonempty lv.Q ∧ Nonempty lv.Ξ := by
  obtain ⟨-, -, -, b, e, -⟩ := h
  obtain ⟨y, hy⟩ : lv.Dom.Nonempty := card_pos.1 ((Nat.zero_le _).trans_lt lv.lt)
  exact ⟨⟨(b.2 fun _ => ⟨y, hy⟩).choose⟩, ⟨e.symm fun _ => (0, 0)⟩⟩

lemma merger_ne {I : Type} [Fintype I] {M : Merger F I} {lag : Bool} (h : M.Built lag) : Nonempty M.Γ := by
  cases lag
  · obtain ⟨d, -, -, e⟩ := h; rw [e]; exact ⟨(0 : F)⟩
  · obtain rfl : M = _ := h; exact ⟨fun _ => 0⟩

theorem tower_small {lag : Bool} {lv : Level B F} (T : Tower lv) : ∀ xs, Nonempty lv.Q → T.Built lag xs →
    ∀ (rs : T.Reads Pos Col) ρ j y p, Small (T.iop rs ρ j y p) := by
  induction T with
  | other next => intro xs _ h; cases xs <;> exact h.elim
  | clear M lag N lay wt =>
    intro xs hq h rs ρ j y p
    have : Nonempty M.Γ := merger_ne h.1
    exact ⟨inferInstance, fun r => small_bind (fun _ => trivial) ⟨inferInstance, fun c => small_bind (fun _ =>
      small_run _ _ _ (ismall_rounds _ _ _)) (small_read _ _)⟩⟩
  | @step lv lv' M lay wt rest ih =>
    rintro (_ | ⟨x', xs⟩) hq h rs ρ j y p
    · exact h.elim
    have : Nonempty M.Γ := merger_ne h.1
    have b := built_ne h.2.1
    refine small_bind (fun _ => trivial) ⟨b.2, fun ξ => ⟨inferInstance, fun m => small_bind (fun o => small_bind
      (fun _ => trivial) (ih xs b.1 h.2.2.2 _ _ _ _ _)) ?_⟩⟩
    have key : ∀ ζ u, Small (ρ.points j y p lv'.L M ζ u fun w cl =>
        (Inner.round lv'.lag (lv'.L * (2 / Fintype.card F)) m.2.1 (wt w) cl
          (Inner.rounds lv'.lag (lv'.L * (2 / Fintype.card F)) w.1 lv'.r)).run lv'.ε
            (fun i => (lv'.z ξ i).1) m.1) := fun ζ u => ⟨inferInstance, fun c => small_bind (fun _ =>
      small_run _ _ _ ⟨inferInstance, fun _ _ => ismall_rounds _ _ _⟩) (small_read _ _)⟩
    split
    exacts [⟨inferInstance, fun ζ => ⟨inferInstance, key ζ⟩⟩, key 0 0]

/-- For each of the nine chains, any grinding rule with at least the listed bits, any digests and any reading rules
into finitely many strings, a live format has every label at most 2^-132 after grinding. -/
theorem hashed_witness [Finite Col] (Lab : Type) [Fintype Lab] [Nonempty Lab] {c : Chain} (hc : c ∈ chains)
    (h : c.Realised B F) (hg : ∀ x ∈ c.rows, x.Ground g) :
    ∃ (lv : Level B F) (T : Tower lv), lv.OK ∧ T.OK ∧ T.Fits ∧ (∃ x xs, c.rows = x :: xs ∧ x.Matches lv ∧ T.Matches x xs ∧
        lv.Built c.lag c.top x ∧ T.Built c.lag xs) ∧
      ∀ (ρ : Unit → Read lv Pos Col) (rs : Unit → T.Reads Pos Col),
      let ι := towerIop (St := Dual F lv.Table × F) (fun _ _ m => Inner.round lv.lag (2 / Fintype.card F) m.2.1 m.2.2.1
        m.2.2.2 (Inner.rounds lv.lag (2 / Fintype.card F) 0 lv.r)) ρ rs
      Small ι ∧ ∃ (K : ℕ) (f : ι.Format (ℕ → ℕ) (Lab × Fin K)), Live g Set.univ ι f ∧ ι.Ground (1 / 2 ^ 132) f := by
  obtain ⟨x, xs, e, lv, T, m, b, -, t1, t2, ok, t3, t4, -⟩ := h
  refine ⟨lv, T, ok, t3, t4, ⟨x, xs, e, m, t1, b, t2⟩, fun ρ rs => ?_⟩
  intro ι
  have : Finite (Dual F lv.Table) := Finite.of_injective _ DFunLike.coe_injective
  have sm : Small ι := ⟨inferInstance, fun u => small_bind (fun _ => trivial)
    ⟨(built_ne b).2, fun ξ => ⟨inferInstance, fun m => small_bind (fun o => small_bind (fun _ => trivial)
      (tower_small T xs (built_ne b).1 t2 _ _ _ _ _)) (small_run _ _ _ (ismall_times _
        ⟨inferInstance, fun _ _ => ismall_rounds _ _ _⟩))⟩⟩⟩
  obtain ⟨K, f, hf⟩ := live_exists (g := g) Lab sm
  have hr : ∀ y ∈ x :: xs, y ∈ rows := fun y hy => chains_cover.2 ▸ List.mem_flatMap.2 ⟨c, hc, e ▸ hy⟩
  have h2 : ∀ y ∈ rows, y.roots = 2 ∧ 132 ≤ y.target := by decide
  refine ⟨sm, K, f, hf, tower_ground m t1 (fun y hy => ⟨rows_hold.2 y (hr y hy), hg y (e ▸ hy), (h2 y (hr y hy)).2⟩)
    (fun y hy => (h2 y (hr y (List.mem_cons_of_mem _ hy))).1) (fun _ _ _ => ?_) hf.grinds⟩
  rw [(h2 x (hr x List.mem_cons_self)).1, Nat.cast_ofNat]
  exact fun _ => ⟨rfl, fun _ => labels_rounds _ _ _⟩

lemma read_onto (lv : Level B F) (h : lv.r + 1 ≤ 8) : ∃ ρ : Read lv B (Tab 8 F), ρ.Onto := by
  obtain ⟨i⟩ : Nonempty (Tab (lv.r + 1) F ↪ Tab 8 F) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.pow_le_pow_right two_pos h))
  have hi : Function.Injective fun w : lv.W => i w := i.injective.comp Subtype.val_injective
  refine ⟨⟨Subtype.val, Function.invFun fun w : lv.W => i w⟩, fun V =>
    ⟨Function.extend Subtype.val (fun x => i (V x)) 0, funext fun x => ?_⟩⟩
  simp only [Subtype.val_injective.extend_apply]
  exact Function.leftInverse_invFun hi _

/-- Reading rules into Tab 8 that store every word exist for all later levels of a tower that matches a list of rows, when every later row has R at most 8. -/
theorem reads_onto [Inhabited F] {lv : Level B F} (T : Tower lv) : ∀ x xs, T.Matches x xs → (∀ y ∈ xs, y.R ≤ 8) →
    ∃ rs : T.Reads B (Tab 8 F), T.Onto rs := by
  induction T with
  | other next => intro x xs h; cases xs <;> exact h.elim
  | clear => exact fun _ _ _ _ => ⟨⟨⟩, trivial⟩
  | @step lv lv' M lay wt rest ih =>
    rintro x (_ | ⟨x', xs⟩) h h8
    · exact h.elim
    obtain ⟨ρ, a⟩ := read_onto lv' (h.2.2.1.2.1.trans_le (h8 x' (by simp)))
    obtain ⟨rs, b⟩ := ih x' xs h.2.2.2 fun y hy => h8 y (List.mem_cons_of_mem _ hy)
    exact ⟨(ρ, rs), a, b⟩

theorem rows_height : ∀ y ∈ rows, y.R ≤ 8 := by decide

/-- The bound of tower_rbr_hashed with 256-bit digests and ε = 2^-132: above 1 at 2^128 queries, below 1/2 at 2^127. -/
theorem hashed_numbers : (1 : ℚ) < 2 ^ 128 * (1 / 2 ^ 132) + 3 * (2 ^ 128) ^ 2 / (2 * 2 ^ 256) ∧
    (2 : ℚ) ^ 127 * (1 / 2 ^ 132) + 3 * (2 ^ 127) ^ 2 / (2 * 2 ^ 256) < 1 / 2 := by norm_num

/-- One grinding function serves all 31 rows. -/
theorem ground_const : ∀ x ∈ rows, x.Ground fun _ => 22 := by
  have : ∀ x ∈ rows, x.gf ≤ 22 ∧ x.gp ≤ 22 ∧ x.gl ≤ 22 := by decide
  exact fun x hx => ⟨.inr (this x hx).1, (this x hx).1, (this x hx).2.1, (this x hx).2.2⟩

/-- All hypotheses of tower_rbr_hashed and tower_rbr_oracle_complete at once, for each of the nine chains, with
256-bit digests, 22 bits of grinding in every round and plain sumcheck as the claim protocol. The samples, points and
merges are the uniform ones of Built, and every set of challenges is nonempty (Small). -/
theorem hashed_closed : ∀ c ∈ chains, ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F) (_ : Fintype F)
    (_ : Inhabited F), Nat.card B = 2 ^ 32 ∧ ∃ (lv : Level B F) (T : Tower lv), lv.OK ∧ T.OK ∧ T.Fits ∧
      (∃ x xs, c.rows = x :: xs ∧ x.Matches lv ∧ T.Matches x xs ∧ lv.Built c.lag c.top x ∧ T.Built c.lag xs) ∧
      ∃ (ρ : Read lv B (Tab 8 F)) (rs : T.Reads B (Tab 8 F)), ρ.Onto ∧ T.Onto rs ∧
      let ι := towerIop (St := Dual F lv.Table × F) (fun (_ : Unit) _ m => Inner.round lv.lag (2 / Fintype.card F) m.2.1
        m.2.2.1 m.2.2.2 (Inner.rounds lv.lag (2 / Fintype.card F) 0 lv.r)) (fun _ => ρ) fun _ => rs
      Small ι ∧ ∃ (K : ℕ) (f : ι.Format (ℕ → ℕ) (Fin (2 ^ 256) × Fin K)),
        Live (fun _ => 22) Set.univ ι f ∧ ι.Ground (1 / 2 ^ 132) f := by
  intro c hc
  obtain ⟨B, F, _, _, _, _, hB, h⟩ := chains_closed c (List.mem_cons_of_mem _ hc)
  let _ : Inhabited F := ⟨0⟩
  have hr : ∀ y ∈ c.rows, y ∈ rows := fun y hy => chains_cover.2 ▸ List.mem_flatMap.2 ⟨c, hc, hy⟩
  obtain ⟨lv, T, a1, a2, a3, ⟨x, xs, e, m, t, b⟩, k⟩ := hashed_witness (Pos := B) (Col := Tab 8 F) (g := fun _ => 22)
    (Fin (2 ^ 256)) hc h fun y hy => ground_const y (hr y hy)
  obtain ⟨ρ, o1⟩ := read_onto lv (m.2.1.trans_le (rows_height x (hr x (by simp [e]))))
  obtain ⟨rs, o2⟩ := reads_onto T x xs t fun y hy => rows_height y (hr y (by simp [e, hy]))
  exact ⟨B, F, _, _, _, _, _, hB, lv, T, a1, a2, a3, ⟨x, xs, e, m, t, b⟩, ρ, rs, o1, o2, k _ _⟩

/-- A verifier that accepts after one coin with a label below 1 has neither property for an empty relation. -/
theorem accept_all_fails {Ch : Type} [Fintype Ch] [Nonempty Ch] {ε : ℝ≥0} (h : ε < 1) (w : Option Unit) :
    let π : Proto (Outcome Unit Unit) := .coin ε Ch fun _ => .done ⟨(), True, w⟩
    ¬ π.Knowledge (fun _ _ => False) ∧ ¬ π.Doomed fun _ _ => False := by
  have one : ∀ E : Ch → Prop, (∀ c, E c) → ¬ Pr E ≤ ε := fun E hE e => by
    rw [Pr, filter_true_of_mem fun c _ => hE c, card_univ, div_self (by exact_mod_cast Fintype.card_ne_zero)] at e
    exact absurd h (not_lt.2 (by exact_mod_cast e))
  refine ⟨fun ⟨bad, b1, b2⟩ => one bad (fun c => by_contra fun hc => ?_) b1, ?_⟩
  · obtain ⟨_, _, e⟩ := b2 c hc trivial; exact e
  · rintro (⟨_, _, e, _⟩ | e)
    exacts [e, one _ (fun _ h => h trivial) e]

/-- All hypotheses of tower_rbr_sound and tower_rbr_complete at once, at the first format of the block proof, with
coded samples, uniform points and merges, plain sumcheck as the claim protocol and total error at most 2^-100.
A nonzero table is in format, reading rules store every word, and for every table in format the commitment to its
columns hands down a claim that the folded row meets at every point. -/
theorem block_closed : ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F) (_ : Fintype F) (lv : Level B F)
    (T : Tower lv), Nat.card B = 2 ^ 32 ∧ rows[4].Matches lv ∧ T.Matches rows[4] [rows[5], rows[6]] ∧
      lv.Built true true rows[4] ∧ T.Built true [rows[5], rows[6]] ∧ 0 < lv.τ ∧ lv.OK ∧ T.OK ∧ T.Fits ∧
      (lv.proto (fun cm st => (lv.plain cm st).times lv.L) T.after).Total (1 / 2 ^ 100) ∧
      (∀ cm st, (lv.plain cm st).First cm.s) ∧
      (∀ cm st f, st.1 f ≠ st.2 → (lv.plain cm st).Sound lv.lag f) ∧
      (∀ (cm : lv.Commit) w f, (cm.s = fun p => lv.val (lv.rest (lv.z cm.ξ) p) (slope lv.lag f)) →
        lv.Honest (lv.plain cm (w, w f)) (lv.z cm.ξ) f) ∧
      (letI : Inhabited F := ⟨0⟩; ∃ (ρ : Read lv B (Tab 8 F)) (rs : T.Reads B (Tab 8 F)), ρ.Onto ∧ T.Onto rs) ∧
      (∃ f : lv.Table, f ≠ 0 ∧ lv.InFormat lv.W f) ∧
      ∀ f : lv.Table, lv.InFormat lv.W f → ∃ cm : lv.Commit, (∀ x, cm.U x = lv.col f x) ∧ lv.Has (lv.z cm.ξ) cm.v f ∧
        (cm.s = fun p => lv.val (lv.rest (lv.z cm.ξ) p) (slope lv.lag f)) ∧
        ∀ y w, ∃ p : lv.Hand, (∃ o, o.y = y ∧ o.w = w ∧ p = cm.hand o) ∧ p.Perfect (foldAll lv.lag y f) ∧
          p.Valid (foldAll lv.lag y f) := by
  obtain ⟨B, F, _, _, _, _, hB, x, xs, e, lv, T, m, b, hW, t, tb, ok, t3, t4, tot, -⟩ :=
    chains_closed ⟨true, true, [rows[4], rows[5], rows[6]]⟩
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  obtain ⟨ξ⟩ := (built_ne b).2
  have hA : lv.A ≤ lv.n := by
    obtain ⟨-, m1, -, m2, -, -, m3, m4, -⟩ := m
    rw [Level.A, m2, m3, m4, Nat.eq_sub_of_add_eq m1]; decide
  let _ : Inhabited F := ⟨0⟩
  obtain ⟨ρ, o1⟩ := read_onto lv (m.2.1.trans_le (by decide))
  obtain ⟨rs, o2⟩ := reads_onto T _ _ t (by decide)
  refine ⟨B, F, _, _, _, _, lv, T, hB, m, t, b, tb, by rw [b.2.1]; decide, ok, t3, t4, tot, fun _ _ _ => rfl,
    fun cm st f hf => Inner.round_sound (Inner.rounds_sound _) hf, fun cm w f hs => ?_,
    ⟨ρ, rs, o1, o2⟩, ⟨1, fun h => one_ne_zero (congrFun (congrFun h default) ⟨0, lt_of_lt_of_le two_pos lv.two⟩), fun I => ?_⟩,
    fun f hf => ⟨⟨fun x => ⟨lv.col f x, lv.col_mem hf x⟩, ξ, fun p => lv.val (lv.z ξ p) f,
      fun p => lv.val (lv.rest (lv.z ξ) p) (slope lv.lag f)⟩, fun _ => rfl, fun _ => rfl, rfl,
      fun y w => ⟨_, ⟨⟨y, True, w, w (foldAll lv.lag y f), fun i => lv.ext (lv.z ξ i).2 (foldAll lv.lag y f), 0⟩,
        rfl, rfl, rfl⟩, ⟨rfl, fun _ => rfl, fun x => lv.ev_foldAll _ _ x⟩, rfl, fun _ => rfl, ?_⟩⟩⟩
  · unfold Level.plain
    rw [hs]
    exact lv.round_honest (lv.rounds_honest _) _ _ _
  · rw [hW]; exact ⟨fun _ _ => ⟨1, map_one (algebraMap B F)⟩, fun _ _ _ _ => rfl⟩
  · refine hA.trans ((Fintype.card_coe _).symm.trans_le (card_le_card fun x _ => ?_))
    exact mem_filter.2 ⟨mem_univ _, lv.ev_foldAll _ _ x⟩

#print axioms block_closed
#print axioms hashed_closed
#print axioms accept_all_fails
end FoldTowerTests.LiveFormat
