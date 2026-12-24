import SixRounds.Birthday.Worlds.Weights
import SixRounds.Birthday.Worlds.Detection

/-!
# The game matches the simulator, step by step

A state is `Covered` if the ideal world supplies the weight that is needed there. We work backwards through the simulator's
cascade: if every state that the game can reach by lucky moves is covered, then so is the state from which it sets out.

In most steps the simulator and the game use the same random words. The exception is the completion of a chain that passes through
no cipher query of the distinguisher, where a new answer of the cipher stands for the game's last `w` draws (`Covered.finish`).
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network Cryptography State Finset

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} [Fintype K] [Fintype X] [Fintype W]
  {s : State net} {j : ℕ} {d : Bool} {σ : Vertex r K X}

/-- The event `P` holds for any log of the simulator's earlier queries, provided that they are checks of the state. -/
def State.AnyLog (s : State net) (P : (K × Bool × X → X) → Memory r Tag W → List (K × Bool × X) → Prop) (E : K × Bool × X → X)
    (M : Memory r Tag W) : Prop := ∀ log, (∀ x ∈ log, s.Asked x) → P E M log

omit [Fintype K] [Fintype X] [Fintype W] in
theorem State.Precedes.anyLog {s' : State net} (h : s.Precedes s') {P E M} (k : s'.AnyLog P E M) : s.AnyLog P E M :=
  fun log asked => k log fun x hx => let ⟨d, σ, check, e⟩ := asked x hx; ⟨d, σ, h.checked check, e⟩

namespace Setting
variable [Nonempty W] [Nonempty X] (S : Setting net)

/-- The ideal weight of `G` and the real weight of `H` add up to at least `1 - risk - slack`, provided that the simulator has
enough random words left. -/
def Covered (s : State net) (G : (K × Bool × X → X) → Memory r Tag W → Prop) (H : (Point r Tag W → W) → Prop) : Prop :=
  ∀ n, r * net.size S.q + r ≤ s.table.length + n → S.need s H ≤ s.idealWeight n fun E ρ => G E (s.table, ρ)

variable {S} {G G' : (K × Bool × X → X) → Memory r Tag W → Prop} {H : (Point r Tag W → W) → Prop}

theorem Covered.mono (h : S.Covered s G' H) (imp : ∀ E ρ, s.Fits E → G' E (s.table, ρ) → G E (s.table, ρ)) : S.Covered s G H :=
  fun n hn => (h n hn).trans ((Precedes.refl s).idealWeight_le (fun _ => id) imp)

omit [Nonempty W] [Nonempty X] in
/-- A state that is not good has risk 1, and there is nothing to prove. -/
theorem need_le_of_good {a : ℝ} (nonneg : 0 ≤ a) (h : s.Good S.q S.t → S.need s H ≤ a) : S.need s H ≤ a := by
  refine (lt_or_ge (s.risk S.q S.t) 1).elim (fun k => h (good_of_risk_lt k)) fun _ => S.need_le.trans ?_
  have : 0 ≤ S.slack := by unfold slack; positivity
  linarith

omit [Nonempty X] in
theorem Covered.of_good (h : s.Good S.q S.t → S.Covered s G H) : S.Covered s G H := fun n hn =>
  need_le_of_good idealWeight_nonneg (h · n hn)

omit [Nonempty W] [Nonempty X] in
/-- The simulator does not run out of random words. -/
theorem enough_words (I : s.Invariant j) (le : j ≤ S.q) (good : s.Good S.q S.t) {n k : ℕ}
    (hn : r * net.size S.q + r ≤ s.table.length + n) (hk : k ≤ r) : ∃ n', n = k + n' := by
  have := length_le_of_count_le (I.count_le good le)
  exact ⟨n - k, by omega⟩

variable [Finite Tag]

/-- The simulator and the game draw in the same way. -/
theorem Covered.draw (I : s.Invariant j) (le : j ≤ S.q) (good : s.Good S.q S.t) {z : Point r Tag W} (hz : z ∉ net.points s.table)
    (room : count s.table z.1 < net.size S.q)
    (next : ∀ y, s.Lucky {z} [(z, y)] → letI s' := s.add {z} [(z, y)]
      s'.Sound ∧ (∀ l, s'.Known l → s.Known l) ∧ (s.Precedes s' → S.Covered s' G H)) :
    S.Covered s (fun E M => G E (Birthday.draw M z)) H := fun n hn => by
  obtain ⟨n, rfl⟩ := enough_words I le good hn (k := 1) z.1.pos
  rw [idealWeight_add, ex_words_succ]
  refine S.need_draw I.sound (I.links.trans le) (I.count_le good le) hz room
    (fun _ => idealWeight_nonneg) fun y lucky => ?_
  obtain ⟨sound, known, covered⟩ := next y lucky
  have later := LuckyMove.precedes ⟨I.sound, batch_draw hz y, lucky⟩ sound fun l k => .inl (known l k)
  exact (covered later n (by simp; omega)).trans (later.idealWeight_le known fun _ _ _ => id)

omit [Nonempty X] in
/-- The game completes a ripe chain that passes through no cipher query by drawing all its missing entries. -/
theorem need_finish (I : s.Invariant j) (le : j ≤ S.q) (f : s.Front d σ) {σ₀ : Vertex r K X} (rear : net.tip s.table (!d) σ = σ₀)
    (first : ahead d σ₀ = r) (roomy : ∀ c ∈ s.long, net.HasRoom c ∨ c = net.chainAt s.table σ) {g : ℕ} (gap : ahead d σ = g)
    {ψ : List W → ℝ} (nonneg : ∀ ys, 0 ≤ ψ ys)
    (h : ∀ ys (s' : State net), ys.length = g → s'.Invariant j → s'.Roomy → s.Precedes s' →
      s'.table = s.table ++ net.path d σ ys → (∀ l, s'.Known l → s.Known l ∨ l d = σ₀) → S.need s' H ≤ ψ ys) :
    S.need s H ≤ (words W g).ex ψ := by
  induction g generalizing s σ ψ with
  | zero =>
    refine h [] s rfl I (fun c hc => (roomy c hc).elim id ?_) (.refl s) (by simp [path]) fun _ => .inl
    rintro rfl ⟨-, e, pos⟩
    have := ahead_not d σ₀
    rcases Bool.eq_or_eq_not e d with rfl | rfl <;> simp only [chainAt, rear, tip_of_not_open f.stop] at pos <;> omega
  | succ g ih =>
    refine need_le_of_good (Law.ex_nonneg _ _ nonneg) fun good => ?_
    have pos : 0 < ahead d σ := by omega
    rw [ex_words_succ]
    refine S.need_draw I.sound (I.links.trans le) (I.count_le good le)
      (fun k => f.stop ⟨pos, k⟩) (I.count_lt_of_ripe good le f.long (f.ripe pos) (f.lacks pos))
      (fun _ => Law.ex_nonneg _ _ fun _ => nonneg _) fun y lucky => ?_
    obtain ⟨I', f', rear', -, short⟩ := I.draw_front f pos lucky
    obtain ⟨later, known⟩ := I.known_draw_front f pos lucky
    refine ih I' f' (rear'.trans rear) (fun c hc => ?_) (by have := net.ahead_next pos y; omega) (fun _ => nonneg _)
      fun ys s' len I'' roomy' later' table known' => h (y :: ys) s' (by simp [len]) I'' roomy' (later.trans later')
        (by simp [table, path]) fun l k => (known' l k).elim (rear ▸ known l) .inr
    obtain six | ⟨old, ne⟩ | e := short c hc
    exacts [.inl (hasRoom_of_length_le six), .inl ((roomy c old).resolve_right ne), .inr e]

/-- The simulator draws only some of those entries. The cipher's answer, which is new, takes the place of the last `w` draws. -/
theorem Covered.finish (I : s.Invariant j) (le : j ≤ S.q) (roomy : s.Roomy) (f : s.Front d σ) {g : ℕ}
    (gap : ahead d σ = g + net.w) (first : ahead d (net.tip s.table (!d) σ) = r)
    (next : ∀ s' : State net, s'.Invariant j → s'.Roomy → s.Precedes s' → s.table.length < s'.table.length → S.Covered s' G' H)
    (imp : ∀ E ys ρ, s.Fits E → ys.length = g →
      G' E (s.table ++ net.fill d σ ys (E (queryAt d (net.tip s.table (!d) σ))), ρ) → G E (s.table, ys ++ ρ)) :
    S.Covered s G H := .of_good fun good n hn => by
  obtain ⟨n, rfl⟩ := enough_words I le good hn (k := g) (by have := ahead_le d σ; omega)
  have := net.width
  refine (need_finish I le f rfl first (fun c hc => .inl (roomy c hc)) gap
    (ψ := fun zs => Nat.card X * s.idealWeight n fun E ρ =>
      E (queryAt d (net.tip s.table (!d) σ)) = (net.walk d σ zs).2.2 ∧ G' E (s.table ++ net.path d σ zs, ρ))
    (fun _ => mul_nonneg (by positivity) idealWeight_nonneg) fun zs s' len I' roomy' later table known => ?_).trans ?_
  · have hT := table ▸ I'.sound.valid
    have last := net.ahead_walk (len.trans gap.symm).le
    have tip : net.tip s'.table d (net.tip s.table (!d) σ) = net.walk d σ zs := by
      rw [table, hT.tip_append, ← hT.tip_walk (fun _ k => List.mem_append_right _ k) (by omega)]
      exact tip_of_not_open fun o => by have := o.1; omega
    obtain ⟨l, hl, e, e'⟩ := I'.sound.known_of_full first (by rw [tip]; omega)
    refine (next s' I' roomy' later (by simp [table]; omega) n (by simp [table]; omega)).trans
      (later.idealWeight_le_new hl (fun l' k => (known l' k).imp_right fun a => I'.sound.known_unique k hl (a.trans e.symm)) d ?_)
    rw [e, e', tip, table]
    exact fun _ _ => And.intro
  · rw [idealWeight_add, ex_words_add]
    refine Law.ex_mono_support _ fun ys hys => ?_
    have len := length_of_mem_words hys
    have room : net.w ≤ ahead d (net.walk d σ ys) := by have := net.ahead_walk (d := d) (σ := σ) (ys := ys) (by omega); omega
    rw [← net.ex_solve room, idealWeight_cases (queryAt d (net.tip s.table (!d) σ))]
    refine Law.ex_mono _ fun y => mul_le_mul_of_nonneg_left ((Precedes.refl s).idealWeight_le (fun _ => id) ?_) (by positivity)
    rw [walk, List.foldl_append, net.walk_solve room]
    rintro E ρ fits ⟨rfl, k⟩
    exact ⟨rfl, imp E ys ρ fits len k⟩

/-- **One step of the simulator is matched by the game.** -/
theorem Covered.advance (I : s.Invariant j) (le : j ≤ S.q) (roomy : s.Roomy)
    (next : ∀ s' : State net, s'.Invariant j → s'.Roomy → s.Precedes s' →
      s'.AtRest ∨ ¬s.AtRest ∧ s.table.length < s'.table.length → S.Covered s' G H) :
    S.Covered s (fun E M => G E ((net.advance M).run E)) H := .of_good fun good => by
  have := net.width
  obtain ⟨rest, run⟩ | ⟨d, σ, f, pos, room, run⟩ | ⟨l, d, hl, six, run⟩ | ⟨d, σ, g, f, gap, first, run⟩ := I.step roomy
  · exact (next s I roomy (.refl s) (.inl rest)).mono fun E ρ fits k => by rwa [run E ρ fits]
  · refine (Covered.draw (G := G) I le good (fun k => f.stop ⟨pos, k⟩)
      (I.count_lt_of_ripe good le f.long (f.ripe pos) (f.lacks pos)) fun y lucky => ?_).mono
      fun E ρ _ k => by rwa [run]
    obtain ⟨I', -, rear, -, short⟩ := I.draw_front f pos lucky
    refine ⟨I'.sound, fun l k => ((I.known_draw_front f pos lucky).2 l k).resolve_right fun e => ?_,
      fun later => next _ I' (fun c hc => ?_) later (.inr ⟨fun rest => rest _ f.long (f.ripe pos), by simp⟩)⟩
    · have := I'.sound.known_start k d
      have := ahead_not d (l d)
      rw [← e] at room
      omega
    · obtain six | ⟨old, -⟩ | rfl := short c hc
      exacts [hasRoom_of_length_le six, roomy c old, fun _ => ⟨!d, room.trans_eq (congrArg _ rear.symm)⟩]
  · intro n hn
    obtain ⟨n, rfl⟩ := enough_words I le good hn (k := net.w) (by have := net.rounds; omega)
    obtain ⟨-, long, ripe⟩ := I.sound.ripe_link hl six
    rw [idealWeight_add]
    refine S.need_fill I.sound (I.links.trans le) (fun i => I.count_lt_of_ripe good le long ripe (ite_eq_left (.inl rfl)))
      hl six (fun _ => idealWeight_nonneg) fun ys ⟨len, lucky⟩ => ?_
    obtain ⟨I', short⟩ := I.fill hl six len lucky
    have known := known_of_short I'.sound short
    have later := LuckyMove.precedes ⟨I.sound, batch_fill I.sound hl six len, lucky⟩ I'.sound fun l k => .inl (known l k)
    exact (next _ I' (roomy.of_short short) later (.inr ⟨fun rest => rest _ long ripe, by simp [gapFill, fill]; omega⟩) n
      (by simp [gapFill, fill]; omega)).trans
        (later.idealWeight_le known fun E ρ fits k => by dsimp only; rwa [run E ys ρ fits len])
  · exact .finish I le roomy f gap first
      (fun s' I' roomy' later more => next s' I' roomy' later (.inr ⟨fun rest => rest _ f.long (f.ripe (by omega)), more⟩))
      fun E ys ρ fits len k => by rwa [run E ys ρ fits len]

/-- **The cascade comes to rest** before the table is full. -/
theorem Covered.cascade {P} {k : ℕ} (I : s.Invariant j) (le : j ≤ S.q) (roomy : s.Roomy)
    (steps : s.AtRest ∨ r * net.size S.q ≤ s.table.length + k)
    (next : ∀ s' : State net, s'.Invariant j → s'.AtRest → s.Precedes s' → S.Covered s' (s'.AnyLog P) H) :
    S.Covered s (s.AnyLog fun E M log => P E ((net.cascade k M).run E) (log ++ (net.cascade k M).asked E)) H := by
  induction k generalizing s with
  | zero =>
    refine .of_good fun good => ?_
    suffices s.AtRest by simpa [Network.cascade] using next s I this (.refl s)
    refine steps.elim id fun full c hc ripe => full.not_gt ?_
    obtain ⟨d, pos⟩ := ripe.2
    simpa [← length_eq_sum_count] using sum_lt_sum (s := univ) (fun i _ => I.count_le good le i)
      ⟨_, mem_univ _, I.count_lt_of_ripe good le hc ripe (ite_eq_left (.inr ⟨d, (net.round_point pos).ge⟩))⟩
  | succ k ih =>
    refine (Covered.advance (G := s.AnyLog fun E M log => P E ((net.cascade k M).run E) (log ++ (net.cascade k M).asked E))
      I le roomy fun s' I' roomy' later progress => ?_).mono fun E ρ _ h log asked => ?_
    · exact (ih I' roomy' (progress.imp_right fun more => by have := steps.resolve_left more.1; omega)
        fun s'' I'' rest later' => next s'' I'' rest (later.trans later')).mono fun _ _ _ => later.anyLog
    · simpa [Network.cascade] using h _ (List.forall_mem_append.2 ⟨asked, I.sound.asked_advance (E := E) ρ⟩)

end Setting
end SixRounds.Birthday
