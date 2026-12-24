import ShiftConjugacy.Williams.Rays
/-!
# Markov codings and their splittings

A coding gives each point a symbol at each time. It is Markov if every sequence in which each pair of neighbours occurs
is the code of a point. Refining a Markov coding by part of the next symbol, or of the previous one, is a step RS → SR
on its transition matrix. These refinements are the state splittings of Williams. Two Markov codings that determine each
other through windows have a common splitting, so steps join their transition matrices (`leadsTo_iff_of_windows`).
-/
namespace ShiftConjugacy.Markov
open Matrix Finset
noncomputable section
variable {X V W E : Type} {c : X → ℤ → V} {d : X → ℤ → W}

/-! ## Codings -/

/-- The same coding, read one unit later. -/
def next (c : X → ℤ → V) : X → ℤ → V := fun x i => c x (i + 1)

/-- The symbols `v` and `w` occur together. -/
def Meet (c : X → ℤ → V) (d : X → ℤ → W) (v : V) (w : W) : Prop := ∃ x i, c x i = v ∧ d x i = w

open Classical in
/-- The 0-1 matrix of the pairs of symbols that occur together. -/
def incidence (c : X → ℤ → V) (d : X → ℤ → W) : Matrix V W ℤ := of fun v w => if Meet c d v w then 1 else 0

/-- The graph of a coding has an edge from each symbol to each one that can follow it. -/
abbrev transitions (c : X → ℤ → V) : Matrix V V ℤ := incidence c (next c)

/-- Every path in the graph is the code of a point. -/
def IsMarkov (c : X → ℤ → V) : Prop := ∀ p : ℤ → V, (∀ i, Meet c (next c) (p i) (p (i + 1))) → ∃ x, c x = p

/-- In the sequence … c₀ d₀ c₁ d₁ …, each symbol is determined by its two neighbours. -/
structure Interleaved (c : X → ℤ → V) (d : X → ℤ → W) : Prop where
  right : ∀ {x y i j}, c x i = c y j → c x (i + 1) = c y (j + 1) → d x i = d y j
  left : ∀ {x y i j}, d x i = d y j → d x (i + 1) = d y (j + 1) → c x (i + 1) = c y (j + 1)

theorem Interleaved.next (h : Interleaved c d) : Interleaved d (next c) := ⟨h.left, h.right⟩

theorem meet_next : Meet (next c) (next d) = Meet c d :=
  funext₂ fun _ _ => propext ⟨fun ⟨x, i, h⟩ => ⟨x, i + 1, h⟩, fun ⟨x, i, h⟩ => ⟨x, i - 1, by simpa [next] using h⟩⟩

theorem incidence_next : incidence (next c) (next d) = incidence c d := by rw [incidence, meet_next, incidence]

theorem incidence_nonneg (c : X → ℤ → V) (d : X → ℤ → W) : Nonneg (incidence c d) := fun v w => by
  rw [incidence, of_apply]; split_ifs <;> simp

theorem IsMarkov.next (h : IsMarkov c) : IsMarkov (next c) := fun p hp => by
  obtain ⟨x, hx⟩ := h (fun i => p (i - 1)) fun i => by simpa [meet_next] using hp (i - 1)
  exact ⟨x, funext fun i => by simp [Markov.next, hx]⟩

/-- Where two points have the same symbol, the past of one can be continued as the other is. -/
theorem IsMarkov.splice (h : IsMarkov c) {x y : X} {i j : ℤ} (e : c x i = c y j) :
    ∃ z, (∀ k ≤ i, c z k = c x k) ∧ c z (i + 1) = c y (j + 1) := by
  obtain ⟨z, hz⟩ := h (fun k => if k ≤ i then c x k else c y (j + (k - i))) fun k => by
    obtain lt | rfl | gt := lt_trichotomy k i
    · rw [ite_eq_left lt.le, ite_eq_left (by omega)]; exact ⟨x, k, rfl, rfl⟩
    · exact ⟨y, j, by simp [e, Markov.next]⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨y, _, rfl, congrArg (c y) (by ring)⟩
  exact ⟨z, fun k hk => by simp [hz, hk], by simp [hz]⟩

/-- Each transition of `c` passes through exactly one symbol of `d`. -/
theorem Interleaved.factor [Fintype W] (h : Interleaved c d) (hd : IsMarkov d) :
    incidence c d * incidence d (Markov.next c) = transitions c := by
  have through {u w v} : Meet c d u w → Meet d (Markov.next c) w v →
      ∃ z i, c z i = u ∧ d z i = w ∧ c z (i + 1) = v := by
    rintro ⟨x, i, rfl, rfl⟩ ⟨y, j, e, rfl⟩
    obtain ⟨z, past, future⟩ := hd.splice e.symm
    exact ⟨z, i, by simpa using h.left (past (i - 1) (by omega)) (past _ (by omega)), past i le_rfl,
      h.left ((past i le_rfl).trans e.symm) future⟩
  ext u v
  simp only [Matrix.mul_apply, incidence, of_apply, ite_zero_mul_ite_zero, mul_one]
  split_ifs with edge
  · obtain ⟨x, i, rfl, rfl⟩ := edge
    refine (Fintype.sum_eq_single (d x i) fun w ne => ite_eq_right fun ⟨a, b⟩ => ?_).trans
      (ite_eq_left ⟨⟨x, i, rfl, rfl⟩, x, i, rfl, rfl⟩)
    obtain ⟨z, j, e, rfl, e'⟩ := through a b
    exact ne (h.right e e')
  · exact sum_eq_zero fun w _ => ite_eq_right fun ⟨a, b⟩ => let ⟨z, j, e, _, e'⟩ := through a b; edge ⟨z, j, e, e'⟩

/-! ## Following the classes of rays -/

variable {κ : Type} [Fintype κ] [DecidableEq κ] {B : Matrix κ κ ℕ}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Let a graph `T` describe X_B, so that the point `x` is at `vertex x s` at time `s` and `past x s` is its ray. We say
that `T` leads to B if there are steps from `T` to B whose product gives the classes of these rays in D_B. -/
def LeadsTo (T : Matrix V V ℤ) (vertex : edgeShift B → ℕ → V) (past : edgeShift B → ℕ → Set (edgeShift B)) : Prop :=
  ∃ R a, PositiveSteps T (toInt B) R ∧ ∀ x s, HasClass (past x s) (atLevel B (s + a) (R (vertex x s)))

/-- One more step, whose matrix R says how each ray breaks into rays of the other graph that end `k` units later. -/
theorem LeadsTo.step {R : Matrix V W ℤ} {S : Matrix W V ℤ} {vertex : edgeShift B → ℕ → V}
    {vertex' : edgeShift B → ℕ → W} {past past' : edgeShift B → ℕ → Set (edgeShift B)}
    (h : LeadsTo (S * R) vertex' past') (hR : Nonneg R) (hS : Nonneg S) (k : ℕ)
    (breaks : ∀ x s (F : W → DimensionModule B), (∀ z, HasClass (past' z (s + k)) (F (vertex' z (s + k)))) →
      HasClass (past x s) (∑ w, R (vertex x s) w • F w)) : LeadsTo (R * S) vertex past := by
  obtain ⟨R', a, steps, classes⟩ := h
  refine ⟨R * R', k + a, .trans (.step S hR hS rfl rfl) steps, fun x s => ?_⟩
  rw [← add_assoc, mul_apply_eq_vecMul, atLevel_vecMul]
  exact breaks x s _ fun z => classes z _

/-- The points that have the same code as `x` up to time `s`. -/
def past (c : X → ℤ → V) (x : X) (s : ℕ) : Set X := {y | ∀ i ≤ (s : ℤ), c y i = c x i}

/-- The graph of the coding leads to B. -/
abbrev CodingLeadsTo (c : edgeShift B → ℤ → V) : Prop := LeadsTo (transitions c) (c · ·) (past c)

variable {c : edgeShift B → ℤ → V} {d : edgeShift B → ℤ → W}

theorem CodingLeadsTo.next (h : CodingLeadsTo c) : CodingLeadsTo (next c) := by
  obtain ⟨R, a, steps, classes⟩ := h
  refine ⟨R, 1 + a, by rwa [transitions, incidence_next], fun x s => ?_⟩
  rw [← add_assoc, show past (Markov.next c) x s = past c x (s + 1) from Set.ext fun y =>
    ⟨fun h i hi => by simpa [Markov.next] using h (i - 1) (by omega), fun h i hi => h (i + 1) (by omega)⟩]
  exact classes x (s + 1)

omit [Fintype κ] [DecidableEq κ] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- A ray of `c` breaks into one ray of `d` for each symbol of `d` that can come next. -/
theorem Interleaved.exists_past (h : Interleaved c d) (hc : IsMarkov c) {x : edgeShift B} {s : ℕ} {w : W}
    (meet : Meet c d (c x s) w) : ∃ z, d z s = w ∧ {y | y ∈ past c x s ∧ d y s = w} = past d z s := by
  obtain ⟨x', j, e, rfl⟩ := meet
  obtain ⟨z, before, after⟩ := hc.splice e.symm
  rw [← h.right ((before _ le_rfl).trans e.symm) after]
  refine ⟨z, rfl, Set.ext fun y => ⟨fun ⟨agree, last⟩ i hi => ?_, fun agree => ⟨fun i hi => ?_, agree _ le_rfl⟩⟩⟩
  · obtain rfl | ne := eq_or_ne i s
    · exact last
    · exact h.right ((agree _ hi).trans (before _ hi).symm) ((agree _ (by omega)).trans (before _ (by omega)).symm)
  · simpa [before i hi] using h.left (agree (i - 1) (by omega)) (agree _ (by omega))

/-- The graphs of two interleaved codings are RS and SR, where R and S are the two incidence matrices. -/
theorem Interleaved.leadsTo (h : Interleaved c d) (hc : IsMarkov c) (hd : IsMarkov d) (leads : CodingLeadsTo d) :
    CodingLeadsTo c := by
  rw [CodingLeadsTo, ← h.next.factor hc.next, incidence_next] at leads
  rw [CodingLeadsTo, ← h.factor hd]
  refine leads.step (incidence_nonneg _ _) (incidence_nonneg _ _) 0 fun x s F hF => .fibers (d · s) fun w => ?_
  rw [incidence, of_apply]
  split_ifs with meet
  · obtain ⟨z, rfl, ray⟩ := h.exists_past hc meet
    rw [one_smul, ray]
    exact hF z
  · rw [zero_smul]
    exact .of_empty fun y hy => meet ⟨y, s, hy.1 _ le_rfl, hy.2⟩

theorem Interleaved.leadsTo_iff (h : Interleaved c d) (hc : IsMarkov c) (hd : IsMarkov d) :
    CodingLeadsTo c ↔ CodingLeadsTo d :=
  ⟨fun leads => h.next.leadsTo hd hc.next leads.next, h.leadsTo hc hd⟩

/-! ## Splittings -/

/-- Passing from `c` to `d` keeps the Markov property and the route to B. -/
def Splits (c : edgeShift B → ℤ → V) (d : edgeShift B → ℤ → W) : Prop :=
  IsMarkov c → IsMarkov d ∧ (CodingLeadsTo c ↔ CodingLeadsTo d)

theorem Splits.trans [Fintype E] [DecidableEq E] {e : edgeShift B → ℤ → E} (h : Splits c d) (h' : Splits d e) :
    Splits c e :=
  fun hc => ⟨(h' (h hc).1).1, (h hc).2.trans (h' (h hc).1).2⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- A path in the graph of a finer coding `d` lies over the code of a point. -/
theorem IsMarkov.refine {c : X → ℤ → V} {d : X → ℤ → W} (hc : IsMarkov c)
    (refines : ∀ {x y i j}, d x i = d y j → c x i = c y j) {p : ℤ → W}
    (hp : ∀ i, Meet d (Markov.next d) (p i) (p (i + 1))) :
    ∃ z, ∀ i, ∃ x j, c z i = c x j ∧ c z (i + 1) = c x (j + 1) ∧ d x j = p i ∧ d x (j + 1) = p (i + 1) := by
  choose x j now later using hp
  have link (i) : c (x i) (j i + 1) = c (x (i + 1)) (j (i + 1)) := refines ((later i).trans (now _).symm)
  obtain ⟨z, hz⟩ := hc (fun i => c (x i) (j i)) fun i => ⟨x i, j i, rfl, link i⟩
  exact ⟨z, fun i => ⟨x i, j i, by rw [hz], by rw [hz, link], now i, later i⟩⟩

/-- An out-splitting adds part of the next symbol. -/
theorem out_splitting (refines : ∀ {x y i j}, d x i = d y j → c x i = c y j)
    (determined : ∀ {x y i j}, c x i = c y j → c x (i + 1) = c y (j + 1) → d x i = d y j) : Splits c d := fun hc => by
  have hd : IsMarkov d := fun p hp => (hc.refine refines hp).imp fun z hz => funext fun i =>
    let ⟨_, _, e, e', now, _⟩ := hz i; (determined e e').trans now
  exact ⟨hd, Interleaved.leadsTo_iff ⟨determined, fun _ => refines⟩ hc hd⟩

/-- An in-splitting adds part of the previous symbol. -/
theorem in_splitting (refines : ∀ {x y i j}, d x i = d y j → c x i = c y j)
    (determined : ∀ {x y i j}, c x i = c y j → c x (i + 1) = c y (j + 1) → d x (i + 1) = d y (j + 1)) :
    Splits c d := fun hc => by
  have hd : IsMarkov d := fun p hp => (hc.refine refines hp).imp fun z hz => funext fun i =>
    let ⟨_, _, e, e', _, later⟩ := hz (i - 1); by simpa using (determined e e').trans later
  exact ⟨hd, (Interleaved.leadsTo_iff ⟨fun e _ => refines e, determined⟩ hd hc).symm⟩

/-- The symbols within distance `n` of time `i`. -/
def window (e : X → ℤ → E) (n : ℕ) (x : X) (i : ℤ) (k : Fin (n + 1)) : E × E := (e x (i + k), e x (i - k))

theorem window_eq_iff {e : X → ℤ → E} {n : ℕ} {x y : X} {i j : ℤ} :
    window e n x i = window e n y j ↔ ∀ k : ℤ, -n ≤ k → k ≤ n → e x (i + k) = e y (j + k) := by
  simp only [funext_iff, window, Prod.mk.injEq, sub_eq_add_neg]
  refine ⟨fun h k _ _ => ?_, fun h k => ⟨h _ (by omega) (by omega), h _ (by omega) (by omega)⟩⟩
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  exacts [(h ⟨m, by omega⟩).1, (h ⟨m, by omega⟩).2]

/-- Splittings add a window of any width of anything that `c` determines. -/
theorem splits_window [Fintype E] [DecidableEq E] {e : edgeShift B → ℤ → E}
    (determined : ∀ {x y i j}, c x i = c y j → e x i = e y j) (n : ℕ) :
    Splits c fun x i => (c x i, window e n x i) := by
  induction n with
  | zero =>
    refine out_splitting (congrArg Prod.fst) fun h _ => Prod.ext h (window_eq_iff.2 fun k _ _ => ?_)
    simpa [show k = 0 by omega] using determined h
  | succ n ih =>
    -- Widen the window on the right by an out-splitting, and then on the left by an in-splitting.
    refine ih.trans (.trans (d := fun x i => ((c x i, window e n x i), e x (i + 1 + n))) ?_ ?_)
    · exact out_splitting (congrArg Prod.fst) fun h h' =>
        Prod.ext h (window_eq_iff.1 (congrArg Prod.snd h') n (by omega) le_rfl)
    apply in_splitting <;> simp only [Prod.mk.injEq, window_eq_iff]
    · exact fun ⟨h, w⟩ => ⟨⟨h, fun k _ _ => w k (by omega) (by omega)⟩,
        by simpa only [add_assoc] using w (1 + n) (by omega) (by omega)⟩
    · refine fun ⟨⟨_, earlier⟩, _⟩ ⟨⟨h, middle⟩, last⟩ => ⟨h, fun k _ _ => ?_⟩
      obtain rfl | ne := eq_or_ne k (1 + n)
      · simpa only [add_assoc] using last
      obtain neg | nonneg := lt_or_ge k 0
      · simpa only [add_assoc] using earlier (1 + k) (by omega) (by omega)
      · exact middle k (by omega) (by omega)

/-- **Two Markov codings that determine each other through windows have a common splitting.** -/
theorem leadsTo_iff_of_windows (hc : IsMarkov c) (hd : IsMarkov d) {m n : ℕ}
    (cd : ∀ {x y i j}, window c m x i = window c m y j → d x i = d y j)
    (dc : ∀ {x y i j}, window d n x i = window d n y j → c x i = c y j) : CodingLeadsTo c ↔ CodingLeadsTo d := by
  have left : Splits c fun x i => ((c x i, window c m x i), window d n x i) :=
    (splits_window id m).trans (splits_window (fun h => cd (congrArg Prod.snd h)) n)
  have right : Splits d fun x i => ((d x i, window d n x i), window c m x i) :=
    (splits_window id n).trans (splits_window (fun h => dc (congrArg Prod.snd h)) m)
  refine (left.trans (out_splitting ?_ ?_) hc).2.trans (right hd).2.symm <;> simp only [Prod.mk.injEq]
  exacts [fun ⟨⟨_, wd⟩, wc⟩ => ⟨⟨dc wd, wc⟩, wd⟩, fun ⟨⟨_, wc⟩, wd⟩ _ => ⟨⟨cd wc, wd⟩, wc⟩]

end
end ShiftConjugacy.Markov
