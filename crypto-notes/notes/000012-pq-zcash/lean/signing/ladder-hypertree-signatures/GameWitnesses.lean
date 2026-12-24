import MainSet
open Finset Walk SiblingCounting
set_option linter.unusedSectionVars false
namespace CodedHypertree.Scheme
open SkipHypertree (Dg pre)
variable {n : ℕ} {K L X O Rnd Msg : Type} [Field K] {C U : ℕ} [NeZero C] (S : Scheme n K L X O Rnd Msg C U)
  (coin : Fin U × Msg → Rnd) (ω : Fin U × {v // Secret S.P v} → X)

/-- for every hash, the second-preimage reduction loses if the rows of the forger's output are the honest inputs -/
theorem not_found (A) (hon : let o := (S.play coin ω A).2
    ∀ D, S.G o.1.1 (S.ak ω o.1.1) o.2.R o.2.c o.1.2 = some D → ∀ ρ, Used S.P ρ →
      Hon (S.par o.1.1) (S.key ω o.1.1) ⟨D.1, D.2, o.2.e⟩ o.2.sx o.2.sB ρ) :
    ¬ S.Found coin ω (S.toFinder A) := by
  rintro ⟨p, e, c⟩
  obtain ⟨D, g, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨ρ, _, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
  exact c.2.2.2.1 (hon D g ρ c.2.1)

/-- Run on m, release m₁ and m₂, and take bottom row t from the second signature if J t holds -/
def splice (u : Fin U) (m₁ m₂ m : Msg) (J : ℕ → Bool) (σ₀ : Sig K L X Rnd C) : Forger n K L X Rnd Msg C U :=
  fun _ => .ask (false, u, m) fun _ => .ask (true, u, m₁) fun a => .ask (true, u, m₂) fun b => .done ((u, m),
    let σ : Row → Sig K L X Rnd C := fun ρ => match ρ with
      | .a k t => if k = S.P.D ∧ J t then b.2.getD σ₀ else a.2.getD σ₀
      | _ => a.2.getD σ₀
    ⟨(a.2.getD σ₀).R, (a.2.getD σ₀).c, (a.2.getD σ₀).e, fun ρ => (σ ρ).sx ρ, fun ρ => (σ ρ).sB ρ⟩)

/-- A digest without a randomizer, with one index I and digits y m. If the paths of m₁ and m₂ cover that of m, two
signatures give a forgery, for every hash. Run does not release m, but it counts against the budget.
The forgery holds no second preimage. -/
theorem splice_forges (hP : Shape S.P) (I) (y : Msg → Fin n → Dg) (hG : ∀ u k R c m, S.G u k R c m = some (I, y m))
    (hI : S.Masked I) (u m₁ m₂ m) (J : ℕ → Bool) (σ₀) (hs : ∀ D, S.Signs ω u (I, D)) (n₁ : m ≠ m₁) (n₂ : m ≠ m₂) (n₃ : m₁ ≠ m₂)
    (hc : ∀ t ≤ n, addr 0 S.P.w t (y (if J t then m₂ else m₁)) = addr 0 S.P.w t (y m)) :
    S.Forge coin ω 3 (S.splice u m₁ m₂ m J σ₀) ∧ ¬ S.Forge coin ω 2 (S.splice u m₁ m₂ m J σ₀) ∧
      ¬ S.Found coin ω (S.toFinder (S.splice u m₁ m₂ m J σ₀)) := by
  classical
  have dg : ∀ p R, S.digest ω p R = some (0, I, y p.2) := fun p R => by
    obtain ⟨C, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne C)
    simp [digest, hG, List.finRange_succ]
  have sg : ∀ m R, S.sign ω (u, m) R = some (S.rowsOf ω u R (0, I, y m)) := fun m R =>
    (S.sign_some ω).2 ⟨_, dg _ _, hs _, rfl⟩
  have rows : ∀ ρ, Used S.P ρ →
      (S.play coin ω (S.splice u m₁ m₂ m J σ₀)).2.2.sx ρ = (S.rowsOf ω u (coin (u, m)) (0, I, y m)).sx ρ ∧
      (S.play coin ω (S.splice u m₁ m₂ m J σ₀)).2.2.sB ρ = (S.rowsOf ω u (coin (u, m)) (0, I, y m)).sB ρ := by
    intro ρ us
    simp only [play, splice, Strat.run, device, if_true, sg, Option.getD_some]
    have e : ∀ m' R, nd S.P (S.route ω u (I, y m')) ρ = nd S.P (S.route ω u (I, y m)) ρ →
        (S.rowsOf ω u R (0, I, y m')).sx ρ = (S.rowsOf ω u (coin (u, m)) (0, I, y m)).sx ρ ∧
        (S.rowsOf ω u R (0, I, y m')).sB ρ = (S.rowsOf ω u (coin (u, m)) (0, I, y m)).sB ρ := fun m' R h => by
      simp only [rowsOf, h, and_self]
    cases ρ with
    | l k i t => exact e _ _ rfl
    | a k t =>
      by_cases c : k < S.P.D
      · simp only [c.ne, false_and, if_false]; exact e _ _ (by simp [nd, c, route])
      · obtain rfl : k = S.P.D := le_antisymm us.1 (not_lt.1 c)
        have := hc t (by simpa [len, par] using us.2)
        simp only [true_and]
        split_ifs at this ⊢ <;> exact e _ _ (by simp [nd, route, this])
  have pe : (S.play coin ω (S.splice u m₁ m₂ m J σ₀)).2.2.e = (S.route ω u (I, y m)).e := by
    simp only [play, splice, Strat.run, device, if_true, sg, Option.getD_some]; rfl
  refine ⟨?_, ?_, S.not_found coin ω _ fun D g ρ us => ?_⟩
  · refine ⟨fun u' T hT => ?_, fun c => by simpa [play, splice, Strat.run, n₁, n₂] using c.1, (I, y m), hG .., ?_⟩
    · refine (card_le_card (t := {m, m₁, m₂}) fun a ha => ?_).trans card_le_three
      have := hT a ha
      simp only [play, splice, Strat.run, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil] at this
      simp; tauto
    · rw [pe]
      exact accept_congr _ _ _ _ rows (S.rows_accept ω hP u (coin (u, m)) (0, I, y m) hI (hs _))
  · intro f
    have := f.1 u {m, m₁, m₂} (by simp [play, splice, Strat.run])
    rw [card_eq_three.2 ⟨_, _, _, n₁, n₂, n₃, rfl⟩] at this; omega
  · obtain rfl : (I, y m) = D := Option.some.inj ((hG ..).symm.trans g)
    rw [pe]
    exact ⟨(rows ρ us).1.trans (if_pos us), (rows ρ us).2⟩

/-- three such bottom paths for the main set, (w, L) = (4, 75), no two of them equal -/
def paths (m : Fin 3) (p : Fin 75) : Dg := if m = 1 ∧ 40 ≤ p.val then 1 else if m = 2 ∧ p.val < 30 then 2 else 0
theorem paths_cover : Function.Injective paths ∧
    ∀ t ≤ 75, addr 0 4 t (paths (if 37 < t then 2 else 1)) = addr 0 4 t (paths 0) := by decide +kernel

/-- at the main set, for every hash and key with valid outputs at the heads on the index (main_valid counts the valid outputs) -/
theorem main_splice {E : Type} (S : Scheme 75 K (Fin 2) X (Bits × E) Rnd (Fin 3) C U) (pts H lab c0 z)
    (hP : S.P = mainSet pts H lab c0 z) (hG : ∀ u k R c m, S.G u k R c m = some (fun _ => 0, paths m))
    (coin ω u σ₀) (hs : ∀ D, S.Signs ω u (fun _ => 0, D)) :
    S.Forge coin ω 3 (S.splice u 1 2 0 (37 < ·) σ₀) ∧
      ¬ S.Found coin ω (S.toFinder (S.splice u 1 2 0 (37 < ·) σ₀)) := by
  refine (S.splice_forges coin ω (hP ▸ main_shape pts H lab c0 z) _ paths hG (fun _ _ _ _ => ?_) u 1 2 0 _ σ₀
    hs (by decide) (by decide) (by decide) ?_).imp_right And.right
  · rw [hP]; simp [mainSet, mask]
  · rw [hP]; simpa [mainSet] using paths_cover.2

/-- Up gives away every row of a signature above the bottom walk, and the head of that walk -/
theorem up_rows (u D ρ) (hs : S.Signs ω u D) (us : Used S.P ρ) (h : ∀ t, ρ ≠ .a S.P.D (t + 1)) :
    (S.up ω u (nd S.P (S.route ω u D) ρ)).2.2 = some (S.key ω u (nd S.P (S.route ω u D) ρ)) := by
  refine if_pos ?_
  cases ρ with
  | l k j t => exact Or.inr ⟨_, _, _, _, rfl, hs k us.1, t, us.2.2.2, rfl⟩
  | a k r =>
    refine Or.inl fun c => ?_
    simp only [nd] at c
    split_ifs at c with h1 h2
    · exact c
    · exact c.2.2.1.ne rfl
    · obtain rfl : k = S.P.D := le_antisymm us.1 (not_lt.1 h1)
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 from c.2.1.ne')
      exact h t rfl

/-- a win in the cover game is a path covered by the paths of at most q other messages -/
theorem cover_spec (q B) (hc : S.Cover coin ω q B) : ∃ u R c m D, ∃ T : Finset Msg, T.card ≤ q ∧ m ∉ T ∧
    S.G u (S.ak ω u) R c m = some D ∧ ∀ t, 0 < t → t ≤ n → ∃ m' ∈ T, ∃ d t',
      S.digest ω (u, m') (coin (u, m')) = some d ∧ S.bottom d.2 t' = S.bottom D t := by
  classical
  obtain ⟨c1, c2, D, c3, c4⟩ := hc
  set r := (B ω).run (S.draw coin ω)
  let T := ((r.1.filter fun p => p.1 ∧ p.2.1 = r.2.1.1).map (·.2.2)).toFinset
  have mem : ∀ m, m ∈ T ↔ (true, r.2.1.1, m) ∈ r.1 := fun m => by
    simp only [T, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨p, ⟨a, b, b'⟩, c⟩ => by rwa [← b, ← b', ← c], fun a => ⟨_, ⟨a, rfl, rfl⟩, rfl⟩⟩
  refine ⟨_, _, _, _, D, T, c1 _ T fun m h => List.mem_map.2 ⟨_, (mem m).1 h, rfl⟩, fun c => c2 ((mem _).1 c), c3,
    fun t a b => ?_⟩
  obtain ⟨m', d, t', e⟩ := c4 t a b
  exact ⟨m', (mem _).2 e.1, d, t', e.2⟩

#print axioms splice_forges
#print axioms main_splice
#print axioms up_rows
#print axioms cover_spec
#print axioms not_found
end CodedHypertree.Scheme
