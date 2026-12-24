import Vrf.Math.Database.Proof.Host
import Common.OracleGames.Proof.RelayTop
/-! # The classical bound

The potential reads the list of all points asked so far. -/
noncomputable section
namespace Vrf.Database
open Classical Common Quantum Quantum.Textbook Function
open scoped ENNReal
variable {X Y K B σ ι α : Type} [Fintype Y] [Nonempty Y] [Fintype ι] {Γ : Game X Y K B σ ι} {N : ℕ} {δ η ε : ℝ} {cost : σ → ℝ≥0∞}

omit [Fintype Y] [Nonempty Y] in
theorem Fresh.table {D : Entries X Y} {x : X} (h : Fresh N D x) (y : Y) : Table (insert (x, y) D) := by
  intro a ha b hb e
  rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
  · rfl
  · exact (h.2.2 b.2 (by rw [show x = b.1 from e]; exact hb)).elim
  · exact (h.2.2 a.2 (by rw [show x = a.1 from e.symm]; exact ha)).elim
  · exact h.1 a ha b hb e
/-- The chance that r more answers lift a load by k. -/
def climb (η : ℝ) (r k : ℕ) : ℝ≥0∞ := r.choose k * .ofReal η ^ k
variable (Γ δ η) in
def pot (r : ℕ) (s : σ) (D : Entries X Y) : ℝ≥0∞ := (if Γ.wins s D then 1 else 0) +
  (r * .ofReal δ + ∑ i, climb η r (Γ.top - Γ.load s i D))
omit [Fintype Y] [Nonempty Y] in
theorem one_le_pot {r s D} (h : Γ.wins s D ∨ Γ.Heavy s D) : 1 ≤ pot Γ δ η r s D := by
  rcases h with h | ⟨i, h⟩
  · rw [pot, if_pos h]; exact le_self_add
  · refine le_add_left (le_add_left (le_trans ?_ (Finset.single_le_sum (f := fun i => climb η r (Γ.top - Γ.load s i D))
      (fun _ _ => zero_le) (Finset.mem_univ i))))
    simp [climb, Nat.sub_eq_zero_of_le h]
omit [Fintype Y] [Nonempty Y] in
theorem pot_mono {r r' s D} (h : r ≤ r') : pot Γ δ η r s D ≤ pot Γ δ η r' s D := by
  unfold pot climb
  gcongr
omit [Fintype ι] in
theorem climb_fresh (ok : Γ.Ok N δ η ε) {s D x} (h : Fresh N D x) (r : ℕ) (i : ι) (hi : Γ.load s i D < Γ.top) :
    ∑' y, unif Y y * climb η r (Γ.top - Γ.load s i (insert (x, y) D)) ≤ climb η (r + 1) (Γ.top - Γ.load s i D) := by
  obtain ⟨k, hk⟩ : ∃ k, Γ.top - Γ.load s i D = k + 1 := ⟨Γ.top - Γ.load s i D - 1, by omega⟩
  obtain ⟨up, rare⟩ := ok.slow s D x i h
  calc _ ≤ ∑' y, unif Y y * ((if Γ.load s i D < Γ.load s i (insert (x, y) D) then 1 else 0) * climb η r k + climb η r (k + 1)) := by
        refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right ?_ _
        have := up y
        have := (ok.grows s D _ (h.table y) (Finset.subset_insert _ _)).2 i
        split_ifs with c
        · rw [show Γ.top - Γ.load s i (insert (x, y) D) = k by omega, one_mul]; exact le_self_add
        · rw [show Γ.top - Γ.load s i (insert (x, y) D) = k + 1 by omega]; exact le_add_self
    _ = .ofReal (pr (unif Y) fun y => Γ.load s i D < Γ.load s i (insert (x, y) D)) * climb η r k + climb η r (k + 1) := by
        simp only [mul_add, ENNReal.tsum_add, tsum_const, ← mul_assoc, ENNReal.tsum_mul_right, ← weigh]
        congr!
    _ ≤ .ofReal η * climb η r k + climb η r (k + 1) := by gcongr
    _ = _ := by rw [hk, climb, climb, climb, Nat.choose_succ_succ']; push_cast; ring
theorem pot_fresh (ok : Γ.Ok N δ η ε) {s D x} (h : Fresh N D x) (r : ℕ) (hw : ¬ (Γ.wins s D ∨ Γ.Heavy s D)) :
    ∑' y, unif Y y * pot Γ δ η r s (insert (x, y) D) ≤ pot Γ δ η (r + 1) s D := by
  rw [not_or] at hw
  simp only [pot, mul_add, ENNReal.tsum_add, tsum_const, Finset.mul_sum, if_neg hw.1]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, weigh]
  have a := ENNReal.ofReal_le_ofReal (ok.rare s D x h hw.1 hw.2)
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => climb_fresh ok h r i (not_le.1 fun c => hw.2 ⟨i, c⟩)
  refine (add_le_add a (add_le_add le_rfl b)).trans (le_of_eq ?_)
  push_cast; ring
theorem pot_step (ok : Γ.Priced N δ η cost) {s D} (c : K) (h : Table D) (hD : D.card ≤ N) (r : ℕ) (hw : ¬ Γ.wins s D) :
    ∑' b, Γ.draw s c b * pot Γ δ η r (Γ.next s c b) D + cost s ≤ pot Γ δ η r s D + ∑' b, Γ.draw s c b * cost (Γ.next s c b) := by
  simp only [pot, mul_add, ENNReal.tsum_add, tsum_const, (ok.ok.late s D c h hD).1, if_neg hw]
  rw [weigh, add_right_comm, zero_add, add_comm]
  exact add_le_add le_rfl (ok.pays s D c h hD hw)
theorem avg_le {β : Type} (p : PMF β) {x c P C : β → ℝ≥0∞} (h : ∀ b ∈ p.support, x b + c b ≤ P b + C b) :
    ∑' b, p b * x b + ∑' b, p b * c b ≤ ∑' b, p b * P b + ∑' b, p b * C b := by
  simpa only [mul_add, ENNReal.tsum_add] using weighted_le p h
theorem cancel {x c M P P' C : ℝ≥0∞} (h1 : x + M ≤ P' + C) (h2 : P' + c ≤ P + M) (h3 : M ≤ C) : x + c ≤ P + C := by
  by_cases hC : C = ⊤
  · simp [hC]
  refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top hC h3)).1 ?_
  calc x + c + M = x + M + c := by ring
    _ ≤ P' + C + c := by gcongr
    _ = P' + c + C := by ring
    _ ≤ P + M + C := by gcongr
    _ = _ := by ring
omit [Fintype Y] [Nonempty Y] in
theorem table_of {T : X → Option Y} {A : Entries X Y} (hA : ∀ x y, T x = some y ↔ (x, y) ∈ A) : Table A :=
  fun a ha b hb e => Prod.ext e (Option.some.inj (((hA a.1 a.2).2 ha).symm.trans (e ▸ (hA b.1 b.2).2 hb)))
/-- The list A holds the oracle's table. -/
theorem counted_run (ok : Γ.Priced N δ η cost) (p : Prog (Call X K) (Call.Reply Y B) α) {r : ℕ}
    (hr : Law.Calls (fun c => !c matches .step _) p r)
    (T : X → Option Y) (s : σ) (D A : Entries X Y) (hA : ∀ x y, T x = some y ↔ (x, y) ∈ A) (hD : D ⊆ A) (hN : A.card + r ≤ N) :
    mean (seen Γ) p (T, s, D) (mark fun s D => Γ.wins s D ∨ Γ.Heavy s D) + cost s ≤
      pot Γ δ η r s A + mean (seen Γ) p (T, s, D) (paid cost) := by
  induction p generalizing r T s D A with
  | ret a =>
    refine add_le_add ?_ (rises_run Γ ok.rises ..)
    rw [mean_ret, mark]
    split_ifs with h
    · have g := ok.ok.grows s D A (table_of hA) hD
      exact one_le_pot (h.imp g.1 fun ⟨i, c⟩ => ⟨i, c.trans (g.2 i)⟩)
    · exact zero_le
  | draw q k ih =>
    simp only [mean_draw]
    simpa only [tsum_const] using avg_le q fun b hb => ih b (hr b hb) T s D A hA hD hN
  | ask c k ih =>
    by_cases hw : Γ.wins s A ∨ Γ.Heavy s A
    · exact add_le_add ((mean_le _ _ _ (mark_le _)).trans (one_le_pot hw)) (rises_run Γ ok.rises ..)
    have new {x} (h : T x = none) (y : Y) (x' y') : update T x (some y) x' = some y' ↔ (x', y') ∈ insert (x, y) A := by
      by_cases e : x' = x
      · subst e; simp [← hA, h, eq_comm]
      · simp [update_of_ne e, hA, e]
    have fresh {x} (h : T x = none) (h1 : 1 ≤ r) := (pot_fresh ok.ok (s := s) (⟨table_of hA, by omega,
      fun y c => by simp [← hA, h] at c⟩ : Fresh N A x) (r - 1) hw).trans (pot_mono (r' := r) (by omega))
    have card (a : X × Y) (h1 : 1 ≤ r) : (insert a A).card + (r - 1) ≤ N := by have := Finset.card_insert_le a A; omega
    cases c with
    | ask x =>
      have h1 : 1 ≤ r := hr.1
      cases h : T x with
      | some y =>
        simp only [ask_some Γ s D _ h]
        exact (ih y (hr.2 y) T s D A hA hD (by omega)).trans (add_le_add (pot_mono (Nat.sub_le ..)) le_rfl)
      | none =>
        simp only [ask_none Γ s D _ h]
        have := avg_le (unif Y) fun y _ => ih y (hr.2 y) _ s D _ (new h y) (hD.trans (Finset.subset_insert _ _)) (card _ h1)
        rw [tsum_const] at this
        exact this.trans (add_le_add (fresh h h1) le_rfl)
    | look x =>
      have h1 : 1 ≤ r := hr.1
      cases h : T x with
      | some y =>
        simp only [look_some Γ s D _ h]
        exact (ih y (hr.2 y) T s _ A hA (Finset.insert_subset ((hA x y).1 h) hD) (by omega)).trans
          (add_le_add (pot_mono (Nat.sub_le ..)) le_rfl)
      | none =>
        simp only [look_none Γ s D _ h]
        have := avg_le (unif Y) fun y _ => ih y (hr.2 y) _ s _ _ (new h y) (Finset.insert_subset_insert _ hD) (card _ h1)
        rw [tsum_const] at this
        exact this.trans (add_le_add (fresh h h1) le_rfl)
    | step c =>
      simp only [step_mean]
      exact cancel (avg_le _ fun b _ => ih b (hr.2 b) T _ D A hA hD hN)
        (pot_step ok c (table_of hA) (by omega) _ fun w => hw (.inl w)) (weighted_le _ fun b _ => rises_run Γ ok.rises ..)
/-- The bound on a win or a heavy record. -/
theorem counted_chance (ok : Γ.Priced N δ η cost) (hδ : 0 ≤ δ) (hη : 0 ≤ η) {c : ℝ} (hc : 0 ≤ c) {J : ℕ} (hJ : Fintype.card ι ≤ J)
    (p : σ → Prog (Call X K) (Call.Reply Y B) α) (hr : ∀ s, Law.Calls (fun c => !c matches .step _) (p s) N)
    (hm : spent Γ (fun s => (fun _ => ()) <$> p s) cost ≤ .ofReal c) (E : σ → Entries X Y → Prop)
    (hE : ∀ s D, E s D → Γ.wins s D ∨ Γ.Heavy s D) :
    chance Γ (fun s => (fun _ => ()) <$> p s) E ≤ N * δ + c + J * (N.choose Γ.top * η ^ Γ.top) := by
  rw [chance_eq, add_right_comm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) hc]
  refine le_trans ?_ (add_le_add le_rfl hm)
  rw [spent_eq, ← tsum_const Γ.start (.ofReal _), ← ENNReal.tsum_add]
  simp only [← mul_add]
  refine weighted_le _ fun s hs => ?_
  have run := counted_run ok (p s) (hr s) (fun _ => none) s ∅ ∅ (by simp) (by simp) (by simp)
  rw [ok.free s hs, add_zero] at run
  refine (mean_mono _ _ _ fun y => ?_).trans (run.trans (add_le_add ?_ le_rfl))
  · unfold mark; split_ifs with a b
    exacts [le_rfl, (b (hE _ _ a)).elim, zero_le, le_rfl]
  · obtain ⟨e1, e2⟩ := ok.ok.empty s hs
    simp only [pot, if_neg e1, e2, zero_add, Nat.sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, climb]
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.ofReal_mul, Nat.cast_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_pow hη]
    gcongr
/-- The game in which nobody wins. -/
def Game.mute (Γ : Game X Y K B σ ι) : Game X Y K B σ ι := { Γ with wins := fun _ _ => False }
omit [Fintype ι] in
theorem Game.Ok.mute (ok : Γ.Ok N δ η ε) : Γ.mute.Priced N 0 η fun _ => 0 :=
  ⟨⟨fun s hs => ⟨id, (ok.empty s hs).2⟩, fun s D D' t h => ⟨id, (ok.grows s D D' t h).2⟩, fun _ _ _ _ _ _ => by simp [Game.mute, pr],
    ok.slow, fun s D k t h => ⟨(ok.late s D k t h).1, fun _ => by simp [Game.mute, pr]⟩⟩, fun _ _ => rfl, fun _ _ => zero_le,
    fun _ _ _ _ _ _ => by simp [Game.mute, pr]⟩
omit [Fintype ι] in
theorem chance_mute (P E) : chance Γ.mute P E = chance Γ P E := by
  have e : answer Γ.mute = answer Γ := by funext c; cases c <;> rfl
  rw [chance, e]; rfl
theorem countedPays : CountedPays := by
  intro Q α R o p q n J top δ η c hp hδ hη hc N b X Y K B σ ι _ _ _ Γ H cost ok hJ ht hH P hs
  have hr (s) : Law.Calls (fun c : Call X K => !c matches .step _) ((H s).run p) N := by
    have := relayed.1 _ _ _ _ _ (H s) o _ _ p 1 n q (hH s) hp
    rwa [one_mul] at this
  subst ht
  refine ⟨counted_chance ok hδ hη hc hJ _ hr hs _ fun _ _ => .inl, ?_⟩
  have := counted_chance ok.ok.mute le_rfl hη le_rfl hJ _ hr (by simp [spent]) Γ.Heavy fun _ _ => .inr
  rw [chance_mute, mul_zero, add_zero, zero_add] at this
  exact this
end Vrf.Database
