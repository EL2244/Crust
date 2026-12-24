import Vrf.Hash.Lottery.Proof.Bias
import Vrf.Hash.Lottery.Proof.TurnsNear
/-! # Keys that join in different epochs, from the bound on labels placed in turn -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum Quantum.Textbook Vrf.Hash.Bias
open scoped ENNReal
theorem checks_move {X Y Key In Lab : Type} {S : Paths X Y Key In} {n} {place place' : Lab → Option (Key × In)} {V}
    (h : S.Checks n place V) (e : ∀ H L, fixed H V = .pure L → ∀ z ∈ L, place' z.1 = place z.1) : S.Checks n place' V :=
  let ⟨V', same, pl, b⟩ := h
  ⟨V', same, pl, fun H L U r z hz => by rw [e H L ((same H).trans (fixed_run r)) z hz]; exact b H L U r z hz⟩
namespace Terms
variable (T : Terms) {X N : Type} {a k : ℕ} {h : History (Post a N) Node} {c : Post a N × Node} {i : Fin a} {u : (Node × Node) × ℕ}
theorem told_range {out : State → Node} {t n : ℕ} {s : State} : ∀ z ∈ T.toldI out t n s, s.slot ≤ z.1.slot ∧ z.1.slot ≤ t := by
  induction hn : t + 1 - s.slot using Nat.strong_induction_on generalizing s with | _ k ih =>
  rw [toldI, told]
  split_ifs with c
  · show ∀ z ∈ (if s.spent = n ∧ T.lands s (T.gap (out s)) ≠ none then [(s, out s)] else
        (s, out s) :: T.toldI out t n (T.next s (T.gap (out s)))), _
    have := T.lt_next s (T.gap (out s))
    split_ifs
    · exact List.forall_mem_singleton.2 ⟨le_rfl, c⟩
    · exact List.forall_mem_cons.2 ⟨⟨le_rfl, c⟩, fun z hz => (ih _ (by omega) rfl z hz).imp_left this.le.trans⟩
  · exact fun _ h => nomatch h
/-- A ticket reads the slots of its window up to its own. -/
theorem tell_range {g pk acc β t π} : ∀ z ∈ T.tellI g pk acc β t π,
    ∃ v s, t / T.window * T.window ≤ s.slot ∧ s.slot ≤ t ∧ z.1 = T.input acc β v s := by
  unfold tellI tell
  split_ifs
  swap; · exact fun _ h => nomatch h
  show ∀ z ∈ (match seek (M := Id) g pk _ π.2 T.m 0 (ChainTree.down (M := Id) g _ π.1) with | none => _ | some n => _ : List _), _
  split
  · exact fun _ h => nomatch h
  split_ifs
  swap; · exact fun _ h => nomatch h
  refine List.forall_mem_cons.2 ⟨⟨true, ⟨t, _⟩, Nat.div_mul_le_self .., le_rfl, rfl⟩, fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  exact ⟨false, y.1, (T.told_range y hy).1, (T.told_range y hy).2, rfl⟩
theorem joined_stays (e : u ∈ joined h i) : u ∈ joined (c :: h) i := by rw [joined, Option.mem_def.1 e]; rfl
theorem joined_old (e : u ∈ joined (c :: h) i) (l : u.2 < h.length) : u ∈ joined h i := by
  rw [joined] at e
  cases j : joined h i with
  | some v => rw [j] at e; exact e
  | none =>
    rw [j, Option.none_or] at e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact absurd l (lt_irrefl _)
theorem pair_eq (e : u ∈ joined h i) : pair h i = u.1 := by rw [pair, Option.mem_def.1 e]; rfl
/-- An input with no account and no beacon. -/
def bare (x : T.In) : T.In := (x.1, { x.2 with account := fun _ => 0, beacon := fun _ => 0 })
def dressed (h : History (Post a N) Node) (x : Fin a × T.In) : Node × T.In :=
  ((pair h x.1).1, x.2.1, { x.2.2 with account := (pair h x.1).2, beacon := beacons h x.2.2.epoch })
def Placed (h : History (Post a N) Node) (x : Fin a × T.In) : Prop := Distinct h ∧ T.bare x.2 = x.2 ∧
  x.2.2.epoch.val < h.length ∧ x.2.2.epoch.val < T.slots / T.epoch ∧ ∃ u ∈ joined h x.1, u.2 ≤ x.2.2.epoch.val
def seat (h : History (Post a N) Node) (x : Fin a × T.In) : Option (Node × T.In) := if T.Placed h x then some (T.dressed h x) else none
theorem seat_some {x v} (e : v ∈ T.seat h x) : T.Placed h x ∧ v = T.dressed h x := by simpa [seat, eq_comm (a := v)] using e
theorem timed {χ : History (Post a N) Node → Post a N → PMF Node} {μ : ℝ} (hμ : ∀ h c b, pr (χ h c) (· = b) ≤ μ) :
    Timed χ T.seat (·.2.2.epoch.val) (·.2.2.epoch.val) a μ := by
  refine ⟨fun h l v e => ?_, fun c h l v e lt => ?_, fun h l l' v e e' => ?_,
    fun h => ⟨Finset.univ.image fun i => (pair h i).1, Finset.card_image_le.trans (by simp), fun l v e => ?_⟩,
    fun h c v => le_trans (pr_mono _ fun b ⟨l, j, e⟩ => ?_) (hμ h c v.2.2.beacon)⟩
  · obtain ⟨p, rfl⟩ := T.seat_some e; exact ⟨p.2.2.1, rfl⟩
  · obtain ⟨⟨d, b, -, j, u, hu, le⟩, rfl⟩ := T.seat_some e
    have old := joined_old hu (le.trans_lt lt)
    refine (if_pos ⟨fun i i' w hw w' hw' => d i i' w (joined_stays hw) w' (joined_stays hw'), b, lt, j, u, old, le⟩).trans ?_
    rw [dressed, dressed, pair_eq hu, pair_eq old, beacons, Function.update_of_ne lt.ne]
  · obtain ⟨⟨d, b, -, -, u, hu, -⟩, rfl⟩ := T.seat_some e
    obtain ⟨⟨-, b', -, -, u', hu', -⟩, k⟩ := T.seat_some e'
    simp only [dressed, pair_eq hu, pair_eq hu', Prod.mk.injEq, Draw.mk.injEq] at k
    refine Prod.ext (d _ _ u hu u' hu' (Prod.ext k.1 k.2.2.1)) ?_
    rw [← b, ← b']; simp only [bare, k.2.1, k.2.2.2.1, k.2.2.2.2.1]
  · obtain ⟨-, rfl⟩ := T.seat_some e; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · obtain ⟨-, rfl⟩ := T.seat_some e
    show b = beacons _ l.2.2.epoch.val
    rw [j, beacons, Function.update_self]
theorem ix_epoch {t : ℕ} (ht : t < T.slots) : (ix (t / T.epoch)).val = t / T.epoch :=
  Nat.mod_eq_of_lt ((T.epoch_small ht).trans_lt (by norm_num))
end Terms
theorem inTurnBound (law : Law) : InTurn := fun X N T e a k χ W μ h0 hμ => by
  let on (h : History (Terms.Post a N) Node) (i : Fin a) := ((Terms.pair h i).1, (Terms.pair h i).2, Terms.beacons h)
  let Ok h (σ : Fin k → Fin a × T.Claim) := Terms.Distinct (N := N) h ∧ ∀ j, T.InTime h (σ j).1 (σ j).2.1
  let f (i : Fin a) (x : T.In) := (i, T.bare x)
  let V h σ := if Ok h σ then T.tells e (on h) σ f else pure []
  let z : Node := fun _ => 0
  let W' (L : List ((Fin a × T.In) × Node)) := ∃ w, W w ∧ ∀ G : Fin a × T.In → Node, (∀ z ∈ L, G z.1 = z.2) →
    ∀ y ∈ w, ∃ n, ⟨y.1.2, n, y.2⟩ ∈ T.whole (fun x => G (y.1.1, x)) z fun _ => z
  have : IsEmpty (chainPaths e T.shape).Dg := inferInstanceAs (IsEmpty Empty)
  have ch h σ : (chainPaths e T.shape).Checks (k * T.checks) (T.seat h) (V h σ) := by
    simp only [V]; split
    swap; · exact .nil
    rename_i o
    refine checks_move (T.checks_tells e (place := some ∘ T.dressed h) _ _ _ fun j v s hs => ?_) fun H L r y hy => if_pos ?_
    · exact congrArg (fun b => some (_, _, Draw.mk _ _ _ (Terms.beacons h b))) (T.ix_epoch hs)
    rw [T.fixed_tells] at r
    cases (PMF.mem_support_pure_iff ..).1 (r ▸ (PMF.mem_support_pure_iff ..).2 rfl)
    obtain ⟨_, x, y⟩ := List.mem_flatten.1 hy
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' ..).1 x
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 y
    obtain ⟨v, s, s1, s2, e1⟩ := T.tell_range p hp
    obtain ⟨t1, u, hu, t2⟩ := o.2 j
    have ep : (T.bare p.1).2.epoch.val = s.slot / T.epoch := by rw [e1]; exact T.ix_epoch (s2.trans_lt (σ j).2.1.2)
    exact ⟨o.1, rfl, ep.trans_lt ((Nat.div_le_div_right s2).trans_lt t1), ep.trans_lt ((Nat.div_lt_iff_lt_mul T.epoch_pos).2
      (by rw [Nat.div_mul_cancel (T.cuts.2.1.trans T.cuts.1)]; exact s2.trans_lt (σ j).2.1.2)), u, hu,
      ((Nat.le_div_iff_mul_le T.epoch_pos).2 (t2.trans s1)).trans ep.ge⟩
  have l1 A : T.joins e χ W k A ≤ inTurn χ (fun h σ => Holds W' <$> V h σ) A := by
    refine pr_le_of (random_le fun g => ?_)
    simp only [fixed_seq, Common.mean_bind]
    refine mean_mono _ fun ⟨σ, h⟩ _ => ?_
    by_cases o : Ok h σ
    · simp only [V, if_pos o, fixed_map, T.fixed_accepted, T.fixed_tells, PMF.pure_map, mean_pure]
      refine ind_mono fun ⟨_, _, w, hw, b⟩ => ⟨_, ⟨w, hw, fun G hG y hy => ?_⟩, List.Subset.refl _⟩
      obtain ⟨l, n, c⟩ := T.tells_fit (on h) σ f (g ∘ e) G hG (b hy)
      exact ⟨n, ((T.candidate_whole l).1 c).1⟩
    · simp only [fixed_map, T.fixed_accepted, PMF.pure_map, mean_pure]
      exact (ind_neg fun ⟨x, y, _⟩ => o ⟨x, y⟩).le.trans zero_le
  have s0 : 0 ≤ a * T.slots * T.slip := by have := T.slip_nonneg; positivity
  have l2 (i : Fintype (Fin a × T.In → Node)) : pr (unif (Fin a × T.In → Node)) (Meets W') ≤ T.holds W + a * T.slots * T.slip := by
    rw [pr_mean, Terms.holds, pr_mean]
    refine toReal_le_add_ofReal (mean_ind_ne_top _ _) s0 ?_
    have := mean_le_add_excess _ _ (φ := fun L : Fin a → List Candidate => ind (∃ w, W w ∧
      ∀ y ∈ w, ∃ n, ⟨y.1.2, n, y.2⟩ ∈ L y.1.1)) (fun _ => ind_le_one _) |>.trans
      (add_le_add_right (excess_le_ofReal (T.wholes_close law (fun _ : Fin a => z) (fun _ => z) (i := i))) _)
    rw [Common.mean_map] at this
    exact le_trans (mean_mono _ fun G _ => ind_mono fun ⟨L, ⟨w, y, x⟩, u⟩ => ⟨w, y, x G u⟩) this
  have few h l u (hu : u ∈ T.seat (a := a) (N := N) h l) : l.2.2.epoch.val < T.slots / T.epoch := (T.seat_some hu).1.2.2.2.1
  refine ⟨fun A q hA => ?_, fun A q d n hA => ?_⟩
  · have b := turns_le (W := W') (chainPaths_ok e T.shape) (T.timed hμ) h0 ch A hA
    rw [← three] at b
    have c0 : (0 : ℝ) ≤ 3 / 2 ^ 256 := div_nonneg (by norm_num) (pow_nonneg zero_le_two _)
    simp only [Bias.Within, Bool.false_eq_true, if_false, Nat.cast_one, one_mul]
    generalize (3 / 2 ^ 256 : ℝ) = c at *
    have : (0 : ℝ) ≤ a * ((q + k * T.checks + a) * c + μ) := by positivity
    push_cast at b
    have := (l1 A).trans (b.trans (add_le_add (l2 _) le_rfl))
    nlinarith
  · have b := turns_quantum (W := W') (chainPaths_ok e T.shape) (T.timed hμ) h0 few ch A hA
    rw [← three] at b
    simpa using b.mono (l1 _) (l2 _)
end Vrf.Hash.Lottery
