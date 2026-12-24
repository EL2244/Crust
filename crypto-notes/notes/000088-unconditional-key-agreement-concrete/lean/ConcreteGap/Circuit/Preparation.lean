import ConcreteGap.Circuit.Family

/-!
# Before the first stage

Alice sends the public string and the first seed. Bob draws his orders. Each party chooses its positions, sends them through
its switches to the rows, makes its one pass, and deals the symbols into the classes.
-/

noncomputable section
namespace ConcreteGap.Family
open Complexity Circuit Layout Parameters
open Finset hiding ext box

variable {F : Family} {ι : Type} [Coded ι] {Γ : Scope F.Side ι} {t : ℕ → ℕ} {j : ℕ}

/-- Bob draws an order for each bucket. -/
theorem HasCoins.orders (coins : F.HasCoins Γ) (Y : Finset (List F2)) :
    F.HasOrders (Γ.assume (·.party = bob))
      (fun a => ∑ y ∈ Y, (F.p a.n).columns / 2 ^ y.length * drawCost (F.p a.n).a (F.p a.n).W) Y := by
  have hA := F.known_a
  have hR := F.known_columns
  induction Y using Finset.induction_on with
  | empty => exact Makes.reindex Bit.zero (fun _ _ => ()) (.const _) (by simp) (by simp)
  | insert y Y new ih =>
    have one : F.HasOrders (Γ.assume (·.party = bob))
        (fun a => (F.p a.n).columns / 2 ^ y.length * drawCost (F.p a.n).a (F.p a.n).W) {y} :=
      Makes.reindex (Makes.each (fun a => (F.p a.n).columns / 2 ^ y.length) (Mat.drawOrder hA.weaken
        (fun p => (F.p p.1.n).orderCoins p.1.run.coin y p.2) (coins.block _ _ fun p k i => (bob, 6, y, p.2, k, i))
        (fun _ _ _ => rfl) F.known_W.weaken) (by ptime)) (fun _ k => k.2) (by ptime) (by count) fun a _ k hk => by
          obtain rfl := mem_singleton.1 hk.2.1; exact ⟨hk.2.2, rfl⟩
    have := Side.ptime_party (R := F.runs)
    exact .as (Makes.union one ih (by ptime [PTime.div_pow])) (by simp) (by simp [new])

theorem HasOrders.bucket (orders : F.HasOrders Γ free F.S.classes) {y : List F2} (hy : y ∈ F.S.classes) :
    Cube F.code (Γ.assume (·.party = bob)) free (fun a => (F.p a.n).columns / 2 ^ y.length) (fun a => (F.p a.n).a)
      (fun a => (F.p a.n).a + (F.p a.n).a) fun a β => orderRow (drawOrder ((F.p a.n).orderCoins a.run.coin y β)) :=
  Makes.reindex orders.within (fun _ k => (y, k)) (by ptime) (fun _ _ => le_rfl) fun _ live _ hk => ⟨⟨live.2, hy, hk⟩, rfl⟩

/-- The shift of Bob's order. -/
theorem HasCoins.shift (coins : F.HasCoins Γ) (y : List F2) (N : F.Side → ℕ) :
    Vec (counted F.code) ((Γ.assume (·.party = bob)).loop N) free (fun p => (F.p p.1.n).a)
      fun p => pad (drawOrder ((F.p p.1.n).orderCoins p.1.run.coin y p.2)).1 :=
  .is (coins.slice _ fun p i => (bob, 5, y, p.2, 0, i)) fun _ _ _ hi => by rw [pad_of_lt _ hi]; rfl

/-- Alice's positions in a class: each tile gets the position of the stage that asks for its label. -/
theorem HasCoins.alicesPositions (coins : F.HasCoins Γ) {y : List F2} (hy : y ∈ F.S.classes) :
    Cube F.code (Γ.assume (¬·.party = bob)) (fun a => (F.p a.n).columns / 2 ^ y.length * (F.p a.n).bucketCost alice y)
      (fun a => (F.p a.n).columns / 2 ^ y.length) (fun a => 2 ^ (F.p a.n).a) (fun a => (F.p a.n).a)
      fun a => a.run.classPositions alice y := by
  classical
  have hA := F.known_a
  have hT := F.known_tiles
  have hR := F.known_columns
  -- The stages that ask for the label `(u, v)`. There is at most one.
  obtain ⟨asks, mem_asks⟩ : ∃ asks : F2 → F2 → Finset ℕ, ∀ u v j,
      j ∈ asks u v ↔ j ∈ range F.S.K ∧ F.S.word j = y ∧ F.S.HasLabel j fun l => if l = 0 then u else v :=
    ⟨fun _ _ => filter _ _, fun _ _ _ => mem_filter⟩
  refine Makes.reindex (Makes.each (fun a => (F.p a.n).columns / 2 ^ y.length) (Makes.each (fun p => (F.p p.1.n).a)
    (let_bits table := Mat.entries (fun _ => 2) (fun _ => 2) (Bit.sumWhere (fun _ => F.S.K) (fun p => p.2 ∈ asks p.1.1.2 p.1.2)
        (coins.get fun p => (alice, 4, [], p.2, p.1.1.1.1.2, p.1.1.1.2)));
      Vec.quadratic (w := fun p => (F.p p.1.1.n).a)
        (fun p u v => ∑ j ∈ range F.S.K with j ∈ asks u v, p.1.1.run.coin (alice, 4, [], j, p.1.2, p.2))
        (fun u v => .is (table.get (fun _ => (u.val, v.val)) fun _ _ => ⟨u.val_lt, v.val_lt⟩) (by simp))
        (coins.slice _ fun p i => (alice, 8, y, p.1.2, 0, i)) (coins.slice _ fun p i => (alice, 8, y, p.1.2, 1, i))
        hA.weaken.weaken hT.weaken.weaken) hA.weaken) (by ptime))
    (fun _ k => (k.1, k.2.2, k.2.1)) (by ptime) (fun a _ => ?_) fun a _ ⟨β, x, i⟩ ⟨hβ, hx, hi⟩ => ⟨⟨hβ, hi, hx⟩, ?_⟩
  · have few (u v) : #{j ∈ range F.S.K | j ∈ asks u v} ≤ #{j ∈ range F.S.K | F.S.word j = y} :=
      card_le_card fun j => by simp +contextual [mem_asks]
    tally
    simp only [bucketCost, ite_true, F.K_eq, F.word_eq]
    gcongr
    exact (sum_le_sum fun _ _ => sum_le_sum fun _ _ => few _ _).trans (by tally; omega)
  · dsimp only at hβ hi ⊢
    rw [Run.classPositions, pad_of_lt _ hi, readsAt, ite_eq_left rfl, Finset.sum_apply, sum_filter, F.K_eq]
    refine sum_congr rfl fun j hj => ?_
    have stage := F.lt_K (mem_range.1 hj) a.n
    have label : (F.p a.n).HasLabel j (((F.p a.n).secretsFrom a.run.coin).label y β (bin _ x)) ↔ (F.p a.n).HasLabel j fun l =>
        if l = 0 then affineForm (F.p a.n).a (fun i => a.run.coin (alice, 8, y, β, 0, i)) (binDigit x)
        else affineForm (F.p a.n).a (fun i => a.run.coin (alice, 8, y, β, 1, i)) (binDigit x) :=
      forall₂_congr fun l hl => by
        have short := hl.trans_le ((F.valid a.n).label_short j stage)
        rw [Parameters.label_eq (z := binDigit x) _ (F.classes_eq a.n ▸ hy) hβ (bin _ x) short fun _ => rfl]
        interval_cases l <;> rfl
    rw [ite_apply]
    refine if_ctx_congr ?_ (fun h => ?_) fun _ => rfl
    · rw [label, mem_asks]; simp only [hj, true_and, F.word_eq, HasLabel, F.label_eq]
    · rw [position_eq _ stage (by rwa [buckets, Layout.depth, h.1])]

/-- The positions of either party in a class. -/
theorem classPositions (coins : F.HasCoins Γ) (orders : F.HasOrders Γ free F.S.classes) {y : List F2} (hy : y ∈ F.S.classes) :
    Cube F.code Γ (fun a => (F.p a.n).columns / 2 ^ y.length * (F.p a.n).bucketCost a.party y)
      (fun a => (F.p a.n).columns / 2 ^ y.length) (fun a => 2 ^ (F.p a.n).a) (fun a => (F.p a.n).a)
      fun a => a.run.classPositions a.party y := by
  have hR := F.known_columns
  refine .mono (Makes.cases (s := fun a => (F.p a.n).columns / 2 ^ y.length * (F.p a.n).bucketCost bob y) (·.party = bob) ?_
    (.is (coins.alicesPositions hy) fun a live _ _ => by rw [Bool.eq_false_iff.2 live.2])
    (.eq Side.ptime_party (.const _))) fun a _ => by cases a.party <;> rfl
  exact .as (Makes.each (fun a => (F.p a.n).columns / 2 ^ y.length) (Mat.bobsPositions F.known_a.weaken
    (o := fun p => drawOrder ((F.p p.1.n).orderCoins p.1.run.coin y p.2)) ((orders.bucket hy).block _ _ fun p k i => (p.2, k, i))
    (coins.shift y _) F.known_tiles.weaken) (by ptime))
    (fun a live k hk => by simp [Run.classPositions, readsAt, live.2, order_eq _ (F.classes_eq a.n ▸ hy) hk.1])
    (by simp [bucketCost])

/-- At a fork, the runs of columns come in pairs. -/
theorem even_runs (a : F.Side) (y : List F2) (hy : y ∈ F.S.forks) :
    (F.p a.n).columns / 2 ^ y.length = 2 * ((F.p a.n).columns / 2 ^ (y.length + 1)) := by
  rw [← F.forks_eq a.n] at hy
  simp only [forks, mem_biUnion, mem_image, mem_range] at hy
  obtain ⟨j, hj, n, hn, same⟩ := hy
  obtain ⟨N, hN⟩ := (Nat.pow_dvd_pow 2 (m := y.length + 1) (by rw [← same, List.length_drop, ← Layout.depth]; omega)).trans
    ((F.valid a.n).dvd_columns j hj)
  rw [hN, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

/-- The settings of the switches are coins. -/
theorem HasCoins.settings (coins : F.HasCoins Γ) (y : List F2) (hy : y ∈ F.S.forks) :
    Mat F.code Γ free (fun a => (F.p a.n).columns / 2 ^ (y.length + 1)) (fun a => 2 ^ (F.p a.n).a)
      fun a => a.run.settings a.party y :=
  have := Side.ptime_party (R := F.runs)
  .is (coins.block _ _ fun a β x => (a.party, 10, y, β, 0, x)) fun a _ k hk => by
    rw [Run.settings, setting_eq _ (F.forks_eq a.n ▸ hy) hk.1, num_bin hk.2]

/-- **The one pass.** -/
theorem pass (coins : F.HasCoins Γ) (orders : F.HasOrders Γ free F.S.classes)
    (string : Cube F.code Γ free (fun a => (F.p a.n).columns) (fun a => 2 ^ (F.p a.n).a)
      (fun a => (F.p a.n).lam * F.S.code.blockLength) fun a ρ x i => a.run.coin (alice, 3, [], ρ, x, i)) :
    Cube F.code Γ (fun a => (F.p a.n).positionsCost a.party + (F.p a.n).passCost) (fun a => (F.p a.n).columns)
      (fun a => 2 ^ (F.p a.n).a) (fun a => (F.p a.n).lam) fun a => a.run.rowSymbols a.party := by
  have hT := F.known_tiles
  have hR := F.known_columns
  have hlam := F.known_lam
  refine .as (let_bits positions := Cube.gathered (setting := fun a => a.run.settings a.party)
      (leaf := fun a => a.run.classPositions a.party)
      (s := fun a y => (F.p a.n).columns / 2 ^ y.length * (F.p a.n).bucketCost a.party y) hR hT even_runs coins.settings F.known_a
      (F.S.depth 0) [] fun y hy => classPositions coins orders (F.wired.1 ▸ List.mem_toFinset.2 hy);
    Makes.each (fun a => (F.p a.n).columns) (Makes.each (fun p => 2 ^ (F.p p.1.n).a) (Vec.symbol F.S.code
      (positions.slice _ (fun p i => (p.1.2, p.2, i)) fun p live i hi =>
        ⟨by simpa using live.1.2, live.2, hi.trans_le (F.rows_fit _).1⟩)
      (string.block (fun p => (F.p p.1.1.n).lam) _ (fun p k i => (p.1.2, p.2, k * F.S.code.blockLength + i))
        fun p live k hk i hi => ⟨live.1.2, live.2, mul_add_lt hk hi⟩)) hT.weaken) hR)
    (fun a _ ⟨ρ, x, k⟩ ⟨(hρ : ρ < _), (hx : x < _), (hk : k < _)⟩ => ?_)
    fun a _ => by simp [positionsCost, passCost, F.forks_eq, F.depth_eq, F.code_eq]
  have short := (F.rows_fit a.n).1
  simp only [← F.code_eq a.n, ← F.forks_eq a.n, ← F.depth_eq a.n, Run.rowSymbols, symbolAt, dite_eq_left hρ, pad_of_lt _ hk,
    BaseCode.symbol, BaseCode.codeBit, BaseCode.forms] at short ⊢
  congr 1
  · exact congrArg _ (funext fun i => if_ctx_congr .rfl (fun hi => by rw [pad_of_lt _ (hi.trans_le short)]; rfl) fun _ => rfl)
  · funext i
    simp only [pad, Run.transcript, coinsOf, assemble, Coin.name, num_bin hx, dite_eq_ite]

variable (F) in
/-- The parties get ready for the first stage. -/
theorem prepare : ∃ (ι : Type) (_ : Coded ι) (Γ : Scope F.Side ι),
    Session Γ (fun n => (F.p n).preparationCost) ∧ F.Ready Γ 0 := by
  have hT : PTime enc fun n => 2 ^ (F.p n).a := F.numbers.snd.fst
  have hR : PTime enc fun n => (F.p n).columns := F.numbers.snd.snd.fst
  have hlam : PTime enc fun n => (F.p n).lam := F.numbers.snd.snd.snd.fst
  have := F.ptime_samplerLength 0
  have := F.ptime_samplerLength 1
  have := F.ptime_hashLength 0
  have coins : F.HasCoins (ownCoins F.runs) := .wires (fun _ c => .inl c) (by ptime) fun _ _ holds => holds
  -- Alice publishes the coins of the first four kinds.
  have session := (Session.start (R := F.runs)).send (c := free) alice (fun n c => c ∈ (F.p n).published)
    (fun _ ω => ω.coin) (.as coins.within (by intros; rfl) (by simp) fun a live c hc => by
      simp only [published, box, mem_union, mem_product, mem_singleton] at hc
      rw [live.2]; tauto)
    (by simp only [published, box, F.code_eq]; ptime) fun n _ => exists_isProj_of_published
  generalize first : Scope.push (ownCoins F.runs) _ _ = Γ₁ at session
  have known : Makes F.code Γ₁ free (fun a c => c ∈ (F.p a.n).published) fun a => a.run.coin := first ▸ .last
  replace coins : F.HasCoins Γ₁ := first ▸ coins.within
  obtain ⟨Γ₂, session, _, orders⟩ := session.compute (Makes.cases (·.party = bob) (coins.orders F.S.classes) (t := free)
    (Makes.reindex Bit.zero (fun _ _ => ()) (.const _) (by simp) fun _ live _ hk => (live.2 hk.1).elim)
    (.eq Side.ptime_party (.const _)))
  obtain ⟨Γ₃, session, _, sheets⟩ := session.compute (let_bits symbols := pass coins.within orders
    (Makes.reindex known.within (fun _ k => (alice, 3, [], k)) (by ptime) (by simp) fun a _ k hk =>
      ⟨by simpa [published, box, F.code_eq, -Prod.exists] using hk, rfl⟩);
    Makes.dealt (setting := fun a => a.run.settings a.party) (rows := fun a => a.run.rowSymbols a.party) F.known_columns
      F.known_tiles even_runs (HasCoins.settings coins.within) F.known_lam (F.S.depth 0) [] (.as symbols (range := by simp)))
  replace known : Makes F.code Γ₂ free (fun a c => c ∈ (F.p a.n).published) fun a => a.run.coin := known.within
  replace coins : F.HasCoins Γ₂ := coins.within
  refine ⟨_, _, Γ₃, session.mono fun n => ?_, coins.within, orders.within, fun k hk => ?_, nofun,
    .is (known.slice _ (fun _ i => (alice, 0, [], 0, 0, i)) (by simp [published, box])) fun _ _ _ hi => ?_,
    .is (known.slice _ (fun _ i => (alice, 1, [], 0, 0, i)) (by simp [published, box])) fun _ _ _ hi => ?_,
    .is (known.slice _ (fun _ i => (alice, 2, [], 0, 0, i)) (by simp [published, box])) fun _ _ _ hi => ?_⟩
  · simp [preparationCost, dealCost, F.classes_eq, F.forks_eq, F.depth_eq]; omega
  · simp only [F.buckets_eq, F.word_eq]
    exact Makes.reindex sheets (fun _ i => (F.S.word k, i)) (by ptime) (by simp) fun _ _ _ hi => ⟨⟨F.word_mem hk, hi⟩, rfl⟩
  all_goals rw [pad_of_lt _ hi]; rfl

end ConcreteGap.Family
