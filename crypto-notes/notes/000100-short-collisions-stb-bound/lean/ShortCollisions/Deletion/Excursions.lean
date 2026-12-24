import ShortCollisions.Deletion.Crowding

/-!
# Excursions

A coalition cannot bet on an edge that it queries itself, so the branching argument misses the trees that are not clean. In such a
tree a path leaves the run `ρ` of the probe and comes back to it through edges of other runs. The latest of these edges, `c`, closes
the loop: its tail is already below an edge of `ρ`, and its head falls into the *basin* of vertices that lead to `ρ`. The gambler of
`ρ` can see that coming, and the basin has only about `T` vertices. So few edges meet all the trees that are not clean.
-/

noncomputable section
namespace ShortCollisions.Deletion
open MD Fintype

variable {V Block α : Type} {S T : ℕ}

/-- At most `k + 1` members of a set have fewer than `k` members before them. -/
theorem count_earliest (P : Pos S T → Prop) {k : ℝ} (nonneg : 0 ≤ k) :
    (count fun c => P c ∧ (count fun c' => rank c' < rank c ∧ P c') < k) ≤ k + 1 := by
  by_cases some : ∃ c, P c ∧ (count fun c' => rank c' < rank c ∧ P c') < k
  · obtain ⟨c, hc, last⟩ := Set.exists_max_image {c | P c ∧ (count fun c' => rank c' < rank c ∧ P c') < k} rank (Set.toFinite _) some
    refine (count_le_add fun c' h => ?_).trans (add_le_add hc.2.le (count_eq c).le)
    exact (last c' h).lt_or_eq.imp (⟨·, h.1⟩) (rank_injective ·)
  · rw [count_eq_zero fun c h => some ⟨c, h⟩]; linarith

namespace Setting
variable (s : Setting V Block α S T) (W : Scale) (H : V × Block → V)

/-- An edge of `ρ` hangs on `c`, or will do so when its turn comes. In the second case only the first `T` such `c` are counted. -/
def Suspects (ρ : Fin S) (c : Pos S T) : Prop := (∃ d, s.Carries W H (rank c) c d ∧ s.Asks H ρ d) ∨
  ∃ x, (s.runs ρ).Asks H T x ∧ (∀ p, rank p < rank c → x ≠ s.edge H p) ∧ ¬s.Old H (H x) ∧
    s.Shadow W H (rank c) c (H x) ∧ s.shadows W H (rank c) (H x) < T

/-- The vertices that lead to the run `ρ` through living edges, after `n` answers. -/
def Basin (n : ℕ) (ρ : Fin S) (v : V) : Prop := Visits s.runs T H ρ v ∨ ∃ c, (rank c < n ∧ s.Lands H ρ c) ∧ s.Shadow W H n c v

section
variable {s W H} {H' : V × Block → V} {ρ : Fin S} {c : Pos S T}

theorem suspects_congr (recent : s.old ≤ c.1) (past : s.Until H H' (rank c))
    (view : (s.runs ρ).view H' T = (s.runs ρ).view H T) : s.Suspects W H' ρ c ↔ s.Suspects W H ρ c := by
  have shadows (v) : s.shadows W H' (rank c) v = s.shadows W H (rank c) v :=
    count_congr fun c' => and_congr_right fun lt => by rw [(past.mono lt.le).shadow_eq le_rfl]
  simp only [Suspects, Asks, past.carries_eq le_rfl, past.shadow_eq le_rfl, past.old_eq recent, Strategy.asks_eq view, shadows]
  refine or_congr (exists_congr fun d => and_congr_right fun h => by rw [past.edge_eq h.1.1.le])
    (exists_congr fun x => and_congr_right fun hx => ?_)
  rw [Strategy.view_eq_iff_asks.1 view x hx]
  exact and_congr_left fun _ => forall₂_congr fun p lt => by rw [past.edge_eq lt.le]

theorem basin_congr {n : ℕ} (past : s.Until H H' n) (view : (s.runs ρ).view H' T = (s.runs ρ).view H T) :
    s.Basin W H' n ρ = s.Basin W H n ρ := by
  ext v
  refine or_congr (by rw [visits_congr view]) (exists_congr fun c => ?_)
  rw [and_assoc, and_assoc]
  refine and_congr_right fun lt => ?_
  simp only [Lands, Asks, past.recent_iff lt, past.edge_eq lt.le, past.head_eq lt, Strategy.asks_eq view, visits_congr view,
    past.shadow_eq lt.le]

/-- On average, an edge is suspected by about `h ν` runs. -/
theorem sum_suspects (hT : 1 ≤ T) (sparse : s.Sparse H W.ν) : ∑ ρ, count (s.Suspects W H ρ) ≤
    (S * T * W.h + 2 * T * ∑ d, ind (s.First H d) * min 1 (s.shadows W H (rank d + 1) (s.head H d) / T)) * W.ν := by
  have oneT : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
  let later (c d : Pos S T) : Prop := s.First H d ∧ rank c < rank d + 1 ∧
    s.Shadow W H (rank c) c (s.head H d) ∧ s.shadows W H (rank c) (s.head H d) < T
  -- A run that suspects `c` visits the head of an edge that `c` carries, or of a later edge that lands in its shadow.
  have each (c) : count (s.Suspects W H · c) ≤ (W.h + count (later c)) * W.ν := by
    refine (count_le_mul (q := fun d => ¬s.Old H (s.head H d) ∧ (s.Carries W H (rank c) c d ∨ later c d))
      (r := fun d ρ => Visits s.runs T H ρ (s.head H d)) ?_ fun d h => sparse _ h.1).trans
      (mul_le_mul_of_nonneg_right ((count_le_add fun _ h => h.2).trans (add_le_add (count_alive (b := (c, false)) le_rfl) le_rfl))
        (by linarith [W.one_le_ν]))
    rintro ρ (⟨d, carries, asks⟩ | ⟨x, asks, unseen, recent, shadow⟩)
    · exact ⟨d, ⟨carries.2.elim fun _ h => h.2.1.2, .inl carries⟩, asks.visits⟩
    · obtain ⟨d, first, rfl⟩ := exists_first (s := s) ⟨ρ, asks⟩
      exact ⟨d, ⟨recent, .inr ⟨first, Nat.lt_succ_of_le (Nat.not_lt.1 (unseen d · rfl)), shadow⟩⟩, Asks.visits asks⟩
  -- A later edge is counted for at most about `T` of the shadows in which it lands.
  have capped (d) : count (later · d) ≤ 2 * T * (ind (s.First H d) * min 1 (s.shadows W H (rank d + 1) (s.head H d) / T)) := by
    by_cases first : s.First H d
    · rw [ind_of first, one_mul]
      rcases min_choice 1 (s.shadows W H (rank d + 1) (s.head H d) / T) with e | e <;> rw [e]
      · exact ((count_mono fun _ h => h.2.2).trans
          (count_earliest (fun c => s.Shadow W H (rank c) c (s.head H d)) (Nat.cast_nonneg T))).trans (by linarith)
      · have all : count (later · d) ≤ s.shadows W H (rank d + 1) (s.head H d) := count_mono fun _ h => ⟨h.2.1, h.2.2.1⟩
        rw [mul_assoc, mul_div_cancel₀ _ (by linarith : (0 : ℝ) < T).ne']
        linarith [count_nonneg (later · d)]
    · rw [count_eq_zero fun _ h => first h.1, ind_of_not first]; simp
  rw [sum_count_comm]
  refine (Finset.sum_le_sum fun c _ => each c).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_count_comm, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (add_le_add (by simp) (Finset.sum_le_sum fun d _ => capped d)) (by linarith [W.one_le_ν])

end

variable [Fintype V]

/-- The gambler of `ρ` bets that a suspected edge falls into his basin, unless the basin has grown too large. -/
def LoopBet (ρ : Fin S) (c : Pos S T) (v : V) : Prop :=
  (s.Suspects W H ρ c ∧ count (s.Basin W H (rank c) ρ) ≤ 3 * T) ∧ s.Basin W H (rank c) ρ v

/-- Some gambler wins at `c`. These edges take the place of the paper's `X₆`. -/
def Returns (c : Pos S T) : Prop := ∃ ρ, s.Recent H c ∧ ¬s.Asks H ρ c ∧ s.LoopBet W H ρ c (s.head H c)

/-- The paper's set `Y`. -/
def Exceptional (d : Pos S T) : Prop :=
  (s.OwnAccident H d ∨ s.Popular W H d) ∨ (∃ ρ, s.Crowded H ρ ∧ s.Lands H ρ d) ∨ s.Returns W H d

section
variable {s W H}

/-- The basin of a run that is not crowded has at most `3 T` vertices. -/
theorem count_basin (thin : s.Thin W) {ρ : Fin S} (calm : ¬s.Crowded H ρ) (n : ℕ) : count (s.Basin W H n ρ) ≤ 3 * T := by
  have shadows : (count fun v => ∃ c, (rank c < n ∧ s.Lands H ρ c) ∧ s.Shadow W H n c v) ≤ T :=
    calc _ ≤ 32 * (S * T ^ 2 / card V) * (((W.h : ℝ) + 1) * (s.depth + 1)) :=
          (count_le_mul (r := s.Shadow W H n) (fun _ h => h) fun c h => count_shadow h.1.le).trans
            (mul_le_mul_of_nonneg_right ((count_mono fun _ h => h.2).trans (not_lt.1 calm)) (by positivity))
      _ = 32 * (S * T) * ((W.h + 1) * (s.depth + 1)) / card V * T := by ring
      _ ≤ T := mul_le_of_le_one_left (Nat.cast_nonneg T) (div_le_one_of_le₀ thin (Nat.cast_nonneg _))
  exact ((count_le_add fun _ h => h).trans (add_le_add (s.count_visits H ρ) shadows)).trans (by linarith)

/-- **An accepted tree is clean or has an exceptional edge.** -/
theorem Accepted.clean_or_exceptional (thin : s.Thin W) {σ : Tree S T} (accepted : s.Accepted W H σ) :
    s.Clean H σ ∨ ∃ d ∈ σ.2, s.Exceptional W H d := by
  refine or_iff_not_imp_right.2 fun none d₀ hd₀ asks₀ => ?_
  -- `d` is an edge of the run that is nearest to the probe, and `c` is the latest edge between them.
  obtain ⟨d, hd, asks, b, node, merges⟩ := (accepted.present.1 d₀ hd₀).nearest (special := s.Asks H σ.1.1.1) hd₀ asks₀
  obtain rfl | ⟨c, ⟨hc, foreign⟩, ⟨b', lower, lands⟩, upper⟩ := node.latest rank_injective
  · exact none ⟨d, hd, .inl (.inl (merges.ownAccident asks))⟩
  have alive (e) (h : (e ∈ σ.2 ∧ ¬s.Asks H σ.1.1.1 e) ∧ rank e < rank c) : s.Alive W H (rank c) e := accepted.alive hc h.1.1 h.2
  -- The way from `d` down to `c` is known when `c` is queried, so the run suspects `c`, unless `d` is popular.
  have suspects : s.Suspects W H σ.1.1.1 c := by
    rcases Nat.lt_or_ge (rank d) (rank c) with early | late
    · exact .inl ⟨d, ⟨accepted.alive hc hd early, b, upper.mono alive, merges⟩, asks⟩
    · refine .inr ⟨s.edge H d, asks, fun p lt => merges.1.1 p (lt.trans_le late), merges.1.2, ⟨b, upper.mono alive, merges.2.1⟩,
        not_le.1 fun many => none ⟨d, hd, .inl (.inr ⟨merges.1.1, many.trans ?_⟩)⟩⟩
      exact count_mono fun _ h => ⟨Nat.lt_succ_of_lt (h.1.trans_le late), h.2⟩
  -- So is the way from `c` down to the run. Hence `c` falls into the basin, which is small unless the run is crowded.
  obtain ⟨basin, e, he, landing⟩ : s.Basin W H (rank c) σ.1.1.1 (s.head H c) ∧ ∃ e ∈ σ.2, s.Lands H σ.1.1.1 e := by
    obtain rfl | ⟨e, he, first, rest⟩ := lower.first
    · exact ⟨.inl lands.2.1.visits, c, hc, lands.1, foreign, lands.2.1.visits⟩
    · have landing : s.Lands H σ.1.1.1 e := ⟨first.1, he.1.2, first.2.1.visits⟩
      exact ⟨.inr ⟨e, ⟨he.2, landing⟩, b', rest.mono alive, lands.2.1⟩, e, he.1.1, landing⟩
  exact none ⟨c, hc, .inr (.inr ⟨_, lands.1, foreign,
    ⟨suspects, count_basin thin (fun crowded => none ⟨e, he, .inr (.inl ⟨_, crowded, landing⟩)⟩) _⟩, basin⟩)⟩

end

variable [Nonempty V] [Finite Block]

/-- The gamblers stake at most `3 T / N` on each edge that they suspect, and win little more than that. -/
theorem few_returns : Usually W.z 1 fun H => s.Sparse H W.ν →
    count (s.Returns W H) ≤ 8 * ((∑ ρ, count (s.Suspects W H ρ)) * (3 * T) / card V) + 2 * W.unit := by
  refine (s.lone_gamblers W (fun H => s.LoopBet W H) fun H H' ρ c recent past view => funext fun v => by
    simp only [LoopBet, suspects_congr recent past view, basin_congr past view]).mono fun H bets sparse => ?_
  have won := bets sparse (fun c ρ => ∃ h : s.Returns W H c, ρ = h.choose) (fun c ρ ⟨h, e⟩ => e ▸ h.choose_spec)
    fun c => (count_le_one fun ρ ρ' ⟨_, e⟩ ⟨_, e'⟩ => e.trans e'.symm).trans W.one_le_ν
  have stakes : ∑ ρ, ∑ c, count (s.LoopBet W H ρ c) ≤ (∑ ρ, count (s.Suspects W H ρ)) * (3 * T) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ _ => (Finset.sum_le_sum fun c _ => ?_).trans (Finset.sum_mul _ _ _).ge
    by_cases h : s.Suspects W H ρ c ∧ count (s.Basin W H (rank c) ρ) ≤ 3 * T
    · rw [ind_of h.1, one_mul]
      exact (count_mono fun _ h => h.2).trans h.2
    · rw [count_eq_zero fun _ (bet : s.LoopBet W H ρ c _) => h bet.1]
      exact mul_nonneg (ind_nonneg _) (by positivity)
  refine (Finset.sum_le_sum fun c _ => ind_le (count_nonneg _) fun h => one_le_count (a := h.choose) ⟨h, rfl⟩).trans (won.trans ?_)
  linarith [div_le_div_of_nonneg_right stakes (Nat.cast_nonneg (card V))]

/-- **There are few exceptional edges.** -/
theorem few_exceptional (hT : 1 ≤ T) (birthday : T ^ 2 ≤ card V) (thin : s.Thin W) (large : S ≤ W.z) :
    Usually W.z (1 + 1 + (2 ^ S + 1)) fun H => s.Sparse H W.ν → count (s.Exceptional W H) ≤ 64 * W.unit := by
  refine (((s.few_ownAccidents W).and (s.few_shadows W hT thin large)).and ((s.few_crowded W).and (s.few_returns W))).mono ?_
  rintro H ⟨⟨accidents, shadows⟩, crowded, returns⟩ sparse
  have posT : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have small : (T : ℝ) ^ 2 / card V ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast birthday) (Nat.cast_nonneg _)
  have kappa : (S : ℝ) * T ^ 2 / card V ≤ S := by rw [mul_div_assoc]; exact mul_le_of_le_one_right (Nat.cast_nonneg S) small
  have hz := W.z_nonneg
  have hunit := W.z_le_unit
  -- A popular edge is charged in full, so there are few of them.
  have popular : count (s.Popular W H) ≤ 2 * W.z := by
    refine (Finset.sum_le_sum fun d _ => ind_le ?_ fun h => ?_).trans shadows
    · exact mul_nonneg (ind_nonneg _) (le_min zero_le_one (div_nonneg (count_nonneg _) posT.le))
    · rw [ind_of h.1, one_mul]; exact le_min le_rfl ((one_le_div posT).2 h.2)
  -- The same charges bound the suspicions, and so the stakes of the bets on returns.
  have suspects : ∑ ρ, count (s.Suspects W H ρ) ≤ 5 / 4 * T * W.unit := by
    refine (sum_suspects hT sparse).trans ((mul_le_mul_of_nonneg_right (c := 5 * T * W.h * W.z) ?_ (by linarith [W.one_le_ν])).trans
      (le_of_eq (by rw [Scale.unit]; ring)))
    have h₁ := mul_le_mul_of_nonneg_right large (mul_nonneg posT.le (Nat.cast_nonneg W.h))
    have h₂ := mul_le_mul_of_nonneg_right W.one_le_h (mul_nonneg posT.le hz)
    linarith [mul_le_mul_of_nonneg_left shadows posT.le]
  have stakes : (∑ ρ, count (s.Suspects W H ρ)) * (3 * T) / card V ≤ 15 / 4 * W.unit :=
    calc _ ≤ 5 / 4 * T * W.unit * (3 * T) / card V := by gcongr
      _ = 15 / 4 * W.unit * (T ^ 2 / card V) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by linarith) small
  refine ((count_le_add fun _ h => h).trans (add_le_add ((count_le_add fun _ h => h).trans (add_le_add (accidents sparse) popular))
    ((count_le_add fun _ h => h).trans (add_le_add (crowded sparse) (returns sparse))))).trans ?_
  linarith

end Setting
end ShortCollisions.Deletion
