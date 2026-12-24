import FoldTower.FoldChain
import FoldTower.LinedByValues
import FoldTower.UniqueDecodingLine
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

lemma doomed_bind {P St Wit : Type} {Rel : St → Wit → Prop} {first : Proto P}
    {f : P → Proto (Outcome St Wit)} (h : first.RBR fun p => (f p).Doomed Rel) :
    (first.bind f).Doomed Rel := by
  induction first with
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih =>
    obtain ⟨bad, b1, b2⟩ := h
    exact Or.inr ((Pr_mono fun c hc => by_contra fun hb => hc (ih c (b2 c hb))).trans b1)
  | done p => exact h

lemma doomed_map {St Wit St' Wit' : Type} {Rel : St → Wit → Prop} {Rel' : St' → Wit' → Prop}
    {π : Proto (Outcome St' Wit')} (st : St) (φ : Wit' → Wit) (acc : Outcome St' Wit' → Prop)
    (ha : ∀ o, acc o → o.accept) (h : ∀ s g, Rel' s g → Rel st (φ g)) (hπ : π.Doomed Rel') :
    (π.bind fun o => .done ⟨st, acc o, o.extracted.map φ⟩).Doomed Rel := by
  induction π with
  | done o => exact fun e => hπ (ha o e)
  | send _ _ ih => exact fun m => ih m (hπ m)
  | coin _ _ _ ih =>
    rcases hπ with ⟨_, f, hf, hb⟩ | hb
    · exact Or.inl ⟨st, φ f, h _ _ hf, fun c => (Proto.all_bind _ _).2 ((hb c).mono fun o ho =>
        ⟨rfl, by rw [ho.2]; rfl⟩)⟩
    · exact Or.inr ((Pr_mono fun c hc hd => hc (ih c hd)).trans hb)

lemma doomed_mono {St Wit : Type} {Rel Rel' : St → Wit → Prop} (h : ∀ s g, Rel s g → Rel' s g)
    {π : Proto (Outcome St Wit)} (hπ : π.Doomed Rel) : π.Doomed Rel' := by
  induction π with
  | done o => exact hπ
  | send _ _ ih => exact fun m => ih m (hπ m)
  | coin _ _ _ ih =>
    rcases hπ with ⟨s, f, hf, hb⟩ | hb
    · exact Or.inl ⟨s, f, h _ _ hf, hb⟩
    · exact Or.inr ((Pr_mono fun c hc hd => hc (ih c hd)).trans hb)

namespace Level
variable {lv : Level B F}

/-- The hypotheses `OK` give the premise of `fold_budget`. -/
theorem premise (h : lv.OK) : ∃ (P : ℕ → ℕ → Prop) (N : ℕ),
    (∀ lam D, P lam D → D + lam * cc lv.n lv.a lv.j ≤ N) ∧ lv.ε = N / Fintype.card F + lv.η ∧
    (∀ U, Pr (fun ξ => ¬ lv.AllLined lv.a P lv.η U (lv.z ξ)) ≤ lv.η) ∧
    ∀ lam D, P lam D → ∀ (U : lv.Oracle (lv.r + 1)) (Λ : Finset lv.Table), #Λ ≤ lam →
      (∀ f ∈ Λ, lv.a - lv.j ≤ #(lv.fit f U)) → #Λ ≤ lv.L := by
  obtain ⟨hk, ha, hJ, -, -, hw⟩ := h
  have hk' : lv.k ≤ lv.a := le_trans (Nat.le_add_right _ _) hk
  unfold ε η L
  rcases e : lv.way with ⟨D, κ⟩ | _ | ⟨ω, d₁, d₂⟩ <;> rw [e] at hw
  · refine ⟨_, D + cc lv.n lv.a lv.j, ?_, rfl, lv.samples_line_folds lv.z hw.2 hJ hk' hw.1, ?_⟩
    · rintro _ _ ⟨rfl, rfl⟩; simp
    · rintro _ _ ⟨rfl, rfl⟩ _ _ h _; exact h
  · refine ⟨_, max (cc lv.n lv.a lv.j) (GG lv.n lv.k lv.a), ?_, (add_zero _).symm,
      fun U => (Pr_false fun ξ => not_not.2 (lv.allLined_unique hw.2 ha U _)).le, ?_⟩
    · rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    · rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) _ _ h _
      · exact h.trans (Nat.zero_le _)
      · exact h
  · refine ⟨_, N0 lv.n lv.k lv.a d₁ d₂ + d₁ * cc lv.n lv.a lv.j, ?_, (add_zero _).symm,
      fun U => (Pr_false fun ξ => not_not.2 (lv.allLined_count hw.2.2 hk' U _)).le, ?_⟩
    · rintro _ _ ⟨rfl, rfl⟩; simp
    · rintro _ _ - U Λ - h
      exact lv.lists hJ hk' U Λ (by simpa [hw.2.1] using h)

/-- The list, with bad sets: the rounds up to the last fold. -/
theorem front (h : lv.OK) : ∃ Λ : lv.Commit → Finset lv.Table,
    (∀ cm, #(Λ cm) ≤ lv.L ∧ ∀ f ∈ Λ cm, lv.InFormat lv.W f ∧ lv.a - lv.j ≤ #(lv.fit f fun x => cm.U x)) ∧
    ∀ U, ∃ bad : lv.Ξ → Prop, Pr bad ≤ lv.η ∧ ∀ cm : lv.Commit, cm.U = U → ¬ bad cm.ξ →
      ∀ (π : Inner F lv.Row lv.τ (lv.r + 1)) (Rel : lv.Table → Prop), π.First cm.s →
      π.Joint lv.lag ({f ∈ Λ cm | ¬ Rel f} : Finset _) →
      (π.run lv.ε (fun p => (lv.z cm.ξ p).1) cm.v).RBR fun o => o.ok → ∀ g, (cm.hand o).Valid g →
        Rel (cm.extract (cm.hand o) g) ∧ cm.extract (cm.hand o) g ∈ Λ cm := by
  obtain ⟨P, N, hP, hε, hη, hL⟩ := premise h
  obtain ⟨hk, ha, -, -, hd, -⟩ := h
  have := fun (cm : lv.Commit) (hA : lv.AllLined lv.a P lv.η (fun x => cm.U x) (lv.z cm.ξ)) =>
    lv.chain hk ha hP hε.ge hA cm.v cm.s
  choose Λ l1 l2 l3 using this
  refine ⟨fun cm => if hA : _ then Λ cm hA else ∅, fun cm => ?_, fun U => ⟨_, hη fun x => U x, ?_⟩⟩
  · dsimp only
    split_ifs with hA
    · obtain ⟨lam, D, hp, hc⟩ := l1 cm hA
      refine ⟨hL _ _ hp _ _ hc (l2 cm hA), fun f hf => ⟨lv.format lv.W (fun x => (cm.U x).2)
        (le_trans ?_ (l2 cm hA f hf)), l2 cm hA f hf⟩⟩
      simp only [add_mul] at hk; omega
    · simp
  · rintro cm rfl hA π Rel h1 h2
    have hA := not_not.1 hA
    simp only [dite_eq_left hA] at h2 ⊢
    refine (π.run_joint _ _ _ _ h2 (l3 cm hA π h1)).mono fun o ho ok g hg => ?_
    obtain ⟨f, hf, e, -, hdec⟩ := ho.1 g hg.2.1 _ rfl hg.2.2
    rw [show cm.extract (cm.hand o) g = f from hdec _ hd]
    exact ⟨by_contra fun hn => ho.2 f (mem_coe.2 (mem_filter.2 ⟨hf, hn⟩)) ⟨ok, e ▸ hg.1⟩, hf⟩

theorem one_level (h : lv.OK) : ∃ Λ : lv.Commit → Finset lv.Table,
    (∀ cm, #(Λ cm) ≤ lv.L ∧ ∀ f ∈ Λ cm, lv.InFormat lv.W f ∧ lv.a - lv.j ≤ #(lv.fit f fun x => cm.U x)) ∧
    ∀ (St : Type) (π : lv.Commit → St → Inner F lv.Row lv.τ (lv.r + 1))
      (Rel : lv.Commit × St → lv.Table → Prop) (next : lv.Hand → Proto (Outcome Unit lv.Row)),
      (∀ cm st, (π cm st).First cm.s) →
      (∀ cm st, (π cm st).Joint lv.lag ({f ∈ Λ cm | ¬ Rel (cm, st) f} : Finset _)) →
      (∀ p, (next p).Doomed fun _ => p.Valid) →
      (lv.proto π next).Doomed fun hd f => Rel hd f ∧ f ∈ Λ hd.1 := by
  obtain ⟨Λ, h1, h2⟩ := front h
  refine ⟨Λ, h1, fun St π Rel next hF hJ hN U => ?_⟩
  obtain ⟨bad, b1, b2⟩ := h2 U
  refine Or.inr ((Pr_mono fun ξ hc => by_contra fun hb => hc fun m => ?_).trans b1)
  refine doomed_bind ((b2 ⟨U, ξ, m.1, m.2.1⟩ rfl hb _ _ (hF _ _) (hJ _ m.2.2)).mono fun o ho => ?_)
  by_cases ok : o.ok
  · exact doomed_map _ _ _ (fun _ h => h.2) (fun _ g hg => ho ok g hg) (hN _)
  · exact Proto.doomed_of_rbr ((Proto.rbr_bind _ _).2 (Proto.rbr_of_forall (fun _ h => ok h.1) _))

/-- The merged left side is linear. -/
lemma merged_linear (p : lv.Hand) {e : ℕ} (ζ : F) (q : lv.Q) (cf : lv.Eqs e → F) :
    ∃ w : Dual F lv.Row, (fun g => p.w g + ∑ i, cf i * p.lhs ζ q g i) = w := by
  let l : lv.Eqs e → Dual F lv.Row := fun
    | .inl i => lv.atL (algebraMap B F (lv.pts q i))
    | .inr (.inl i) => lv.extL (p.zc i)
    | .inr (.inr _) => lv.atL ζ
  refine ⟨p.w + ∑ i, cf i • l i, funext fun g => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rcases i with _ | _ | _ <;> rfl

variable {V : Type} [AddCommGroup V] [Module F V] {τ h e L : ℕ} {lag : Bool}

/-- The joint bound, the points: one member is charged for the points, all for the merging. -/
theorem points_joint (hs : Spread lv.pts) {M : Merger F (lv.Eqs e)} (hM : Merge M.cf M.m) (p : lv.Hand)
    (ζ u : F) {G : Finset lv.Row} (hL : #G ≤ L) (hG : ∀ g ∈ G, ¬ p.Valid g)
    (h1 : ∀ g ∈ G, ∀ g' ∈ G, (Fin e → (lv.poly g).eval ζ = u) → (Fin e → (lv.poly g').eval ζ = u) → g = g')
    {K : lv.Side → F → Inner F V τ h} {Λ : Set (Tab h V)}
    (hK : ∀ n (w : Dual F lv.Row) cl, (∀ g ∈ G, w g ≠ cl) → (K (n, w) cl).Joint lag Λ) :
    (p.points L M ζ u K).Joint lag Λ := by
  let tr : lv.Q → lv.Row → Prop := fun q g => p.w g = p.cl ∧ ∀ i, p.lhs ζ q g i = p.rhs (e := e) u q i
  have hq : Pr (fun q => ∃ g ∈ G, tr q g) ≤ (((lv.A - 1 : ℕ) : ℝ) / lv.n) ^ lv.t := by
    by_cases h0 : ∃ q, ∃ g ∈ G, tr q g
    · obtain ⟨q₀, g₀, m₀, t₀⟩ := h0
      have : #(lv.fitRow g₀ p.word) ≤ lv.A - 1 := by
        have := not_le.1 fun h' => hG g₀ m₀ ⟨t₀.1, fun i => t₀.2 (.inr (.inl i)), h'⟩
        omega
      refine (Pr_mono ?_).trans ((hs (lv.fitRow g₀ p.word)).trans (by rw [Fintype.card_coe]; gcongr))
      rintro q ⟨g, m, t⟩ i
      rw [← h1 g m g₀ m₀ (fun i => t.2 (.inr (.inr i))) fun i => t₀.2 (.inr (.inr i))]
      exact lv.mem_fitRow.2 (t.2 (.inl i))
    · exact (Pr_false fun q hq => h0 ⟨q, hq⟩).le.trans (by positivity)
  refine ⟨fun c => ∃ g ∈ G, p.w g + ∑ i, M.cf c.2 i * p.lhs ζ c.1 g i =
    p.cl + ∑ i, M.cf c.2 i * p.rhs u c.1 i, ?_, fun c hc => ?_⟩
  · refine (Pr_prod_le (Bad := fun q => ∃ g ∈ G, tr q g) (q := L * (M.m / Fintype.card F)) zero_le_one
      (by positivity) (fun _ _ => Pr_le_one _) fun q hq => ?_).trans ?_
    · refine (Pr_union G _ (ε := M.m / Fintype.card F) fun g hg => ?_).trans (by gcongr)
      refine (Pr_mono fun γ e => ?_).trans (hM (p.w g - p.cl) (fun i => p.lhs ζ q g i - p.rhs u q i) ?_)
      · simp only [mul_sub, sum_sub_distrib]; linear_combination e
      · by_contra hn
        rw [not_or, not_not, not_not] at hn
        exact hq ⟨g, hg, sub_eq_zero.1 hn.1, fun i => sub_eq_zero.1 (congrFun hn.2 i)⟩
    · simp only [ptsErr, NNReal.coe_add, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
      rw [mul_one, mul_div_assoc]; gcongr
  · obtain ⟨w, hw⟩ := merged_linear p ζ c.1 (M.cf c.2)
    dsimp only
    rw [hw]
    exact hK _ w _ fun g hg e => hc ⟨g, hg, (congrFun hw g).trans e⟩

/-- The joint bound, the extra value. -/
theorem extra_joint {G : Finset lv.Row} (hL : #G ≤ L) {K : F → F → Inner F V τ h} {Λ : Set (Tab h V)}
    (hK : ∀ ζ u, (∀ g ∈ G, ∀ g' ∈ G, (Fin (if 1 < L then 1 else 0) → (lv.poly g).eval ζ = u) →
      (Fin (if 1 < L then 1 else 0) → (lv.poly g').eval ζ = u) → g = g') → (K ζ u).Joint lag Λ) :
    (lv.extra L K).Joint lag Λ := by
  unfold extra
  split_ifs with h1
  · refine ⟨fun ζ => ∃ s ∈ powersetCard 2 G, ∃ g g', g ≠ g' ∧ s = {g, g'} ∧
      (lv.poly g).eval ζ = (lv.poly g').eval ζ, ?_, fun ζ hζ u => hK ζ u fun g m g' m' e e' =>
        by_contra fun ne => hζ ⟨{g, g'}, mem_powersetCard.2 ⟨?_, card_pair ne⟩, g, g', ne, rfl, ?_⟩⟩
    · refine (Pr_union _ _ (ε := (lv.k - 1 : ℕ) / Fintype.card F) fun s hs => ?_).trans ?_
      · obtain ⟨x, y, ne, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hs).2
        have h0 : lv.poly x - lv.poly y ≠ 0 := sub_ne_zero.2 (lv.poly_inj.ne ne)
        have hd := (natDegree_lt_iff_degree_lt h0).2 (deg_sub_lt (lv.poly_deg x) (lv.poly_deg y))
        refine (Pr_mono ?_).trans (Inner.Pr_root h0 (by omega))
        rintro ζ ⟨g, g', -, e, e'⟩
        rw [eval_sub, sub_eq_zero]
        rcases Set.pair_eq_pair_iff.1 (by simpa using congrArg (fun s : Finset lv.Row => (s : Set lv.Row)) e)
          with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [e', e'.symm]
      · simp only [zetaErr, card_powersetCard, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
        rw [mul_div_assoc]; gcongr
    · simp [insert_subset_iff, m, m']
    · exact (e ⟨0, by simp [h1]⟩).trans (e' ⟨0, by simp [h1]⟩).symm
  · exact hK 0 0 fun g m g' m' _ _ => card_le_one.1 (by omega) g m g' m'
end Level

/-- The joint bound for a next level. -/
theorem test_joint {lv lv' : Level B F} (hs : Spread lv.pts)
    {M : Merger F (lv.Eqs (if 1 < lv'.L then 1 else 0))} (hM : Merge M.cf M.m)
    {lay : lv.Row → lv'.Table} {wt : lv.Side → Dual F lv'.Table} (hE : Extends lay wt)
    (p : lv.Hand) (s : Fin lv'.τ → F) {Λ : Finset lv'.Table} (hL : #Λ ≤ lv'.L)
    (hΛ : ∀ f ∈ Λ, (∃ g, lay g = f) ∧ ¬ p.Valid (Function.invFun lay f)) :
    (lv.extra lv'.L fun ζ u => p.points lv'.L M ζ u fun w cl =>
      Inner.round lv'.lag (lv'.L * (2 / Fintype.card F)) s (wt w) cl
        (Inner.rounds lv'.lag (lv'.L * (2 / Fintype.card F)) w.1 lv'.r)).Joint lv'.lag Λ := by
  have hG : #(Λ.image (Function.invFun lay)) ≤ lv'.L := card_image_le.trans hL
  refine Level.extra_joint hG fun ζ u h1 => Level.points_joint hs hM p ζ u hG ?_ h1 fun n w cl hw =>
    Inner.round_joint s hL fun f hf => ?_
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
    exact (hΛ f hf).2
  · rw [← Function.invFun_eq (hΛ f hf).1, hE]
    exact hw _ (mem_image_of_mem _ hf)

lemma rounds_ok {V : Type} [AddCommGroup V] [Module F V] {τ n : ℕ} {lag : Bool} {e ε : ℝ≥0} :
    ∀ (h : ℕ) (w : Dual F (Tab h V)) cl z v,
      ((Inner.rounds (τ := τ) lag e n h w cl).run ε z v).RBR fun o => o.ok
  | 0, _, _, _, _ => trivial
  | h + 1, _, _, _, _ => fun _ _ => Proto.rbr_coin_of_forall fun _ =>
      (Proto.rbr_bind _ _).2 (rounds_ok h _ _ _ _)

theorem clear_rbr {lv : Level B F} (hs : Spread lv.pts) {M : Merger F (lv.Eqs 0)} (hM : Merge M.cf M.m)
    {V : Type} [AddCommGroup V] [Module F V] (lag : Bool) {N : ℕ} {g : lv.Row} {T : Tab N V}
    {wt : lv.Side → Dual F (Tab N V)} (hE : ∀ n (w : Dual F lv.Row), wt (n, w) T = w g) (p : lv.Hand)
    (hg : ¬ p.Valid g) :
    ((p.points 1 M 0 0 fun w cl => Inner.rounds (τ := 0) lag (2 / Fintype.card F) w.1 N (wt w) cl).run 0
      ![] ![]).RBR fun o => o.w (foldAll lag o.y T) ≠ o.cl := by
  refine (Inner.run_joint (lag := lag) _ _ _ {T} (fun o => o.ok) (Level.points_joint hs hM p 0 0
    (G := {g}) (by simp) (by simpa using hg) (by simp) fun n w cl hw => ?_) ?_).mono
    fun o ho e => ho.2 _ rfl ⟨ho.1, e⟩
  · have := Inner.joint_times (L := 1) (Inner.rounds (τ := 0) lag (2 / Fintype.card F) n N (wt (n, w)) cl)
      {T} (by simp) fun f hf => Inner.rounds_sound _ _ _ _ (by
        rw [mem_singleton.1 hf, hE]; exact hw g (mem_singleton_self _))
    simpa [Inner.rounds_times] using this
  · refine Proto.rbr_coin_of_forall fun c => ?_
    dsimp only
    rw [Inner.rounds_times]; exact rounds_ok _ _ _ _ _

lemma test_first {lv : Level B F} {V : Type} [AddCommGroup V] [Module F V] {τ h L : ℕ} {s : Fin τ → F}
    {K : F → F → Inner F V τ h} (hK : ∀ ζ u, (K ζ u).First s) : (lv.extra L K).First s := by
  unfold Level.extra
  split_ifs
  exacts [hK, hK 0 0]

theorem Tower.after_doomed {lv : Level B F} (T : Tower lv) : Spread lv.pts → T.OK →
    ∀ p, (T.after p).Doomed fun _ => p.Valid := by
  induction T with
  | other next => exact fun _ h => h
  | clear M lag N lay wt =>
    intro hs h p g
    by_cases hg : p.Valid g
    · refine Or.inl ⟨(), g, hg, fun c => (Proto.all_bind _ _).2 (Proto.all_of_forall (fun o => ?_) _)⟩
      exact ⟨rfl, rfl⟩
    · exact Proto.doomed_of_rbr ((Proto.rbr_bind _ _).2 (clear_rbr hs h.1 lag (h.2 · · g) p hg))
  | step lv' M lay wt rest ih =>
    intro hs ⟨h', hM, _, hW, hE, hR⟩ p
    obtain ⟨Λ, l1, l2⟩ := Level.one_level h'
    refine doomed_map _ _ _ (fun _ h => h) (fun _ _ h => h.1)
      (l2 Unit _ (fun _ f => p.Valid (Function.invFun lay f)) _
        (fun cm _ => test_first fun _ _ _ _ => rfl) (fun cm _ => test_joint hs hM hE p cm.s
          ((card_filter_le _ _).trans (l1 cm).1) fun f hf => ?_) (ih h'.2.2.2.1 hR))
    exact ⟨(hW f).1 ((l1 cm).2 f (mem_filter.1 hf).1).1, (mem_filter.1 hf).2⟩

theorem main {lv : Level B F} (h : lv.OK) : ∃ Λ : lv.Commit → Finset lv.Table,
    (∀ cm, #(Λ cm) ≤ lv.L ∧ ∀ f ∈ Λ cm, lv.InFormat lv.W f ∧ lv.a - lv.j ≤ #(lv.fit f fun x => cm.U x)) ∧
    ∀ (T : Tower lv) (St : Type) (π : lv.Commit → St → Inner F lv.Row lv.τ (lv.r + 1))
      (Wit : lv.Commit × St → lv.Table → Prop), T.OK → (∀ cm st, (π cm st).First cm.s) →
      (∀ cm st f, lv.InFormat lv.W f → ¬ Wit (cm, st) f → (π cm st).Sound lv.lag f) →
      (lv.proto (fun cm st => (π cm st).times lv.L) T.after).Doomed fun hd f => Wit hd f ∧ f ∈ Λ hd.1 := by
  obtain ⟨Λ, l1, l2⟩ := Level.one_level h
  exact ⟨Λ, l1, fun T St π Wit hT hF hS => l2 St _ Wit _
    (fun cm st => Inner.first_times _ (hF cm st)) (fun cm st => Inner.joint_times _ _
      ((card_filter_le _ _).trans (l1 cm).1) fun f hf =>
        hS cm st f ((l1 cm).2 f (mem_filter.1 hf).1).1 (mem_filter.1 hf).2)
    (T.after_doomed h.2.2.2.1 hT)⟩
end FoldTowerTests
