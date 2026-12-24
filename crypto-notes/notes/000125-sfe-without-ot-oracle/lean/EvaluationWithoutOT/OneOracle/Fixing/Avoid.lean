import EvaluationWithoutOT.OneOracle.Fixing.Tables
import EvaluationWithoutOT.OneOracle.Goals
import EvaluationWithoutOT.Background.Conditioning

/-!
# One oracle avoids all the rare events

The paper uses the Borel–Cantelli lemma. Here the probabilities of all the bad events, collisions included, sum to less
than one. So any finite number of them can be avoided, and by compactness all of them can.
-/

noncomputable section
namespace EvaluationWithoutOT
open Filter

variable {Addr Req Ans : Type} (S : ℕ → Service Addr Req Ans)

/-- The tables could have been drawn, and have no collision. This is the paper's set Ω. -/
structure Typical (O : Tables Addr) : Prop where
  collisionFree : ∀ κ, CollisionFree S O κ
  possible : ∀ s, upTo s O ∈ (tablesLaw S s).support

/-! ## Collisions are unlikely -/

theorem collisionFree_dependsOn {κ s : ℕ} (le : κ ≤ s) : DependsOn (CollisionFree S · κ) {c | c.κ ≤ s} :=
  fun x y e => by simp only [CollisionFree, IsKeyFor, fun j a => e (.gen ⟨κ, j, a⟩) le]

private theorem pairs_div_publicKeys_le (S : Service Addr Req Ans) (κ : ℕ) :
    Fintype.card (Role × Fin S.keys × Fin S.keys) * (1 / S.publicKeys κ : ℝ) ≤ 1 / (8 * 2 ^ κ) := calc
  _ = (S.keys : ℝ) ^ 2 / (S.keys + 1) ^ 4 / (8 * 2 ^ κ) := by simp [Service.publicKeys, field]; ring
  _ ≤ _ := by
    gcongr
    exact div_le_one_of_le₀ (mod_cast pow_le_pow S.keys.le_succ S.keys.succ_pos (by norm_num)) (by positivity)

/-- A union bound over the pairs of keys. -/
theorem unlikely_collision (κ : ℕ) : Unlikely S (1 / (8 * 2 ^ κ)) fun O => ¬CollisionFree S O κ := by
  refine .intro (s := κ) (fun x y e => congrArg Not (collisionFree_dependsOn S le_rfl e)) ?_
  let Collide : Role × Fin (S κ).keys × Fin (S κ).keys → Tables Addr → Prop
    | (j, a, b), O => a.val ≠ b.val ∧ O (.gen ⟨κ, j, a⟩) = O (.gen ⟨κ, j, b⟩)
  have each : ∀ pair, (tablesLaw S κ).pr (Collide pair) ≤ 1 / (S κ).publicKeys κ := by
    rintro ⟨j, a, b⟩
    by_cases same : a.val = b.val
    · rw [Law.pr_eq_zero _ fun _ h => h.1 same]; positivity
    refine (Law.pr_mono _ fun _ => And.right).trans
      ((indepCells_tablesLaw S κ).pr_cell_eq_le (by simpa using same) fun v => ?_)
    exact (congrArg (Law.pr · (· = v)) (tablesLaw_map_live (S := S) (s := κ) (c := .gen ⟨κ, j, a⟩) a.2 le_rfl)).trans_le
      (pr_uniformBelow_eq_le ((S κ).publicKeys_pos κ) v)
  refine le_trans (Law.pr_mono _ fun O collision => ?_)
    ((Law.pr_exists_le_card_mul_const _ each).trans (pairs_div_publicKeys_le ..))
  simp only [CollisionFree, not_forall] at collision
  obtain ⟨j, v, a, b, ha, hb, ne⟩ := collision
  exact ⟨(j, ⟨a, ha.1⟩, ⟨b, hb.1⟩), ne, ha.2.trans hb.2.symm⟩

/-! ## Compactness -/

/-- If the beginnings of a sequence of tables come from finite sets, then there is a table each of whose beginnings
occurs infinitely often. It is the limit along an ultrafilter. -/
theorem exists_limit_table (X : ℕ → Tables Addr) (U : ℕ → Finset (Tables Addr))
    (h : ∀ s, ∀ᶠ n in atTop, upTo s (X n) ∈ U s) :
    ∃ O : Tables Addr, ∀ s, ∃ᶠ n in atTop, ∀ c, c.κ ≤ s → X n c = O c := by
  have limit (s : ℕ) : ∃ L ∈ U s, ∀ᶠ n in hyperfilter ℕ, upTo s (X n) = L :=
    (Ultrafilter.eventually_exists_mem_iff (U s).finite_toSet).1 <|
      ((h s).filter_mono Nat.hyperfilter_le_atTop).mono fun _ mem => ⟨_, mem, rfl⟩
  choose L _ limit using limit
  refine ⟨fun c => L c.κ c, fun s => .filter_mono (Eventually.frequently ?_) Nat.hyperfilter_le_atTop⟩
  filter_upwards [(Set.finite_Iic s).eventually_all.2 fun κ _ => limit κ] with n same c le
  simp [← same c.κ le, upTo]

section
variable {S} {E : ℕ → Tables Addr → Prop}

/-- The first `n` events have a total probability below 1. -/
theorem exists_avoiding_first (h : ∀ k, Unlikely S ((1 / 2) ^ k / 4) (E k)) (n : ℕ) :
    ∃ O, (∀ s ≤ n, upTo s O ∈ (tablesLaw S s).support) ∧ ∀ k < n, ¬E k O := by
  obtain ⟨s', le, each⟩ :=
    ((eventually_ge_atTop n).and ((eventually_all_finset (Finset.range n)).2 fun k _ => h k)).exists
  obtain ⟨O, possible, good⟩ := (tablesLaw S s').exists_not_of_pr_lt_one <|
    ((Law.pr_exists_mem_le _ (Finset.range n) E).trans (Finset.sum_le_sum fun k hk => (each k hk).2)).trans_lt
      (by rw [← Finset.sum_div]; linarith [sum_geometric_two_le n])
  exact ⟨O, fun s hs => tablesLaw_map_upTo (S := S) (hs.trans le) ▸ Law.mem_support_map.2 ⟨O, possible, rfl⟩,
    fun k hk bad => good ⟨k, Finset.mem_range.2 hk, bad⟩⟩

/-- A limit of such tables avoids all the events, since each involves only finitely many security parameters. -/
theorem exists_avoiding (h : ∀ k, Unlikely S ((1 / 2) ^ k / 4) (E k)) :
    ∃ O, (∀ s, upTo s O ∈ (tablesLaw S s).support) ∧ ∀ k, ¬E k O := by
  choose X possible good using exists_avoiding_first h
  obtain ⟨O, limit⟩ := exists_limit_table X (fun s => (tablesLaw S s).support) fun s =>
    (eventually_ge_atTop s).mono fun n => possible n s
  refine ⟨O, fun s => ?_, fun k bad => ?_⟩
  · obtain ⟨n, agree, le⟩ := ((limit s).and_eventually (eventually_ge_atTop s)).exists
    have same : upTo s (X n) = upTo s O := funext fun c => ite_congr rfl (agree c) fun _ => rfl
    exact same ▸ possible n s le
  · obtain ⟨s, dep, -⟩ := Eventually.exists (h k)
    obtain ⟨n, agree, lt⟩ := ((limit s).and_eventually (eventually_gt_atTop k)).exists
    exact good n k lt (dep agree ▸ bad)

/-- Some typical oracle avoids one bad event for each string. The `k`-th event above is that there is a collision at
the security parameter `k`, or a bad event for a string of length `k`. -/
theorem exists_typical {F : BitString → Tables Addr → Prop} (h : ∀ d, Unlikely S (1 / (8 * 4 ^ d.length)) (F d)) :
    ∃ O, Typical S O ∧ ∀ d, ¬F d O := by
  have total (k : ℕ) : 1 / (8 * 2 ^ k) + Fintype.card (Fin k → Bool) * (1 / (8 * 4 ^ k) : ℝ) ≤ (1 / 2) ^ k / 4 := by
    rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by norm_num [← mul_pow], one_div_pow,
      show (Fintype.card (Fin k → Bool) : ℝ) = 2 ^ k by simp]
    field_simp
    norm_num
  have each (k : ℕ) (d : Fin k → Bool) : Unlikely S (1 / (8 * 4 ^ k)) (F (List.ofFn d)) := by
    simpa only [List.length_ofFn] using h (List.ofFn d)
  obtain ⟨O, possible, good⟩ := exists_avoiding fun k => ((unlikely_collision S k).or (.union (each k))).mono (total k)
  exact ⟨O, ⟨fun κ => by_contra fun collision => good κ (.inl collision), possible⟩,
    fun d bad => good d.length (.inr ⟨d.get, by rwa [List.ofFn_get]⟩)⟩

end

/-- The distribution of the oracle. -/
def sessionsOracle : RandomOracle (Tables Addr) (Query Req) (Answer Ans) where
  answer := oracle S
  price := price S
  Typical := Typical S
  Rare t E := ∃ F, Unlikely S (1 / (8 * 4 ^ t)) F ∧ ∀ O ∈ E, Typical S O → F O
  rare_empty t :=
    ⟨fun _ => False, .intro (s := 0) (fun _ _ _ => rfl) (by rw [Law.pr_false]; positivity), fun _ h _ => h⟩
  rare_mono := fun ⟨F, hF, sub⟩ le sub' => ⟨F, hF.mono (by gcongr; norm_num), fun O h => sub O (sub' h)⟩
  avoid E rare := by
    choose F unlikely sub using rare
    obtain ⟨O, typical, good⟩ := exists_typical unlikely
    exact ⟨O, typical, fun d bad => good d (sub d O bad typical)⟩

/-! ## What honest parties need from a typical oracle -/

variable {S} {O : Tables Addr}

theorem Typical.gen_lt (h : Typical S O) (k : Key) : O (.gen k) < (S k.κ).publicKeys k.κ := by
  simpa [upTo, Cell.κ] using gen_lt_publicKeys (h.possible k.κ) k

theorem Typical.session_mem (h : Typical S O) {κ : ℕ} {sk : Role → ℕ} (valid : ∀ j, sk j < (S κ).keys) :
    session O κ sk ∈ (S κ).sessionLaw.support := by
  rw [← tablesLaw_map_session le_rfl valid]
  exact Law.mem_support_map.2 ⟨_, h.possible κ, funext fun a => ite_eq_left le_rfl⟩

/-- Without collisions, the oracle finds the right secret keys. -/
theorem CollisionFree.resolve_eq {κ : ℕ} (h : CollisionFree S O κ) {sk : Role → ℕ} (valid : ∀ j, sk j < (S κ).keys) :
    resolve S O ⟨κ, fun j => O (.gen ⟨κ, j, sk j⟩)⟩ = some sk :=
  theOnly_eq_some.2 ⟨fun j => ⟨valid j, rfl⟩, fun _ h' => funext fun j => h j _ _ _ (h' j) ⟨valid j, rfl⟩⟩

end EvaluationWithoutOT
