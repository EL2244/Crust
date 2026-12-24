import Vrf.Hash.KeyGen.Proof.Noted
/-! # The last real run is nearly a simulated one -/
noncomputable section
namespace Vrf.Hash.KeyGen
open Classical Common Vrf.Core Vrf.Bounds Function
open scoped ENNReal
variable {P : Type} {Y : P → Type} {S : Scheme P Y} {x : ℕ → S.In} {a : S.Aux} {ν : (x : P) → PMF (Y x)}
  {w : PMF (Cand S)} {i : ℕ} {T T' V W W' : Table P Y}

variable (S x ν) in
/-- The chance that the simulated run of a candidate drawn by weight misses y. -/
def loss (w : PMF (Cand S)) (i : ℕ) (W : Table P Y) (y : Option S.Out) : ℝ≥0∞ :=
  mean w fun c => mean (lazy ν (guess S x c i) (c.2.union W)) fun o => ind (o ≠ y)
theorem loss_le_one {y} : loss S x ν w i W y ≤ 1 := mean_le_one _ fun _ => mean_ind_le_one ..
/-- The number of hidden points. -/
def hid (V W T : Table P Y) : ℝ≥0∞ := (dom T \ dom (V.union W)).encard
variable (S x ν) in
def hit (w : PMF (Cand S)) (i : ℕ) (V W T : Table P Y) : ℝ≥0∞ :=
  ex ν (trial S x w i) T fun r _ => ind (∃ z ∈ dom T \ dom (V.union W), z ∈ dom r.2)
theorem trial_le (y) (h : Le (V.union W) T) : ex ν (trial S x w i) T (fun r _ => ind (r.1 ≠ y)) ≤
    loss S x ν w i (V.union W) y + hit S x ν w i V W T := by
  simp only [trial, hit, loss, ex_bind, ex_sample, ← mean_add, ex_lazy]
  exact mean_mono _ fun c _ => real_le_sim c.2 _ (f := fun o => ind (o ≠ y)) (fun _ => ind_le_one _) h le_rfl
theorem reach_trial {r} (h : Reach (trial S x w i) T r T') : Le r.2 T' ∧ dom T' ⊆ dom T ∪ dom r.2 := by
  obtain ⟨c, U, h, k⟩ := reach_bind h; obtain rfl := (reach_sample.1 h).2
  exact ⟨k.noted_le, k.noted_dom⟩
theorem trial_count : hit S x ν w i V W T + ex ν (trial S x w i) T (fun r U => hid V (r.2.union W) U) ≤ hid V W T := by
  rw [hit, ← ex_add]
  refine ex_le fun r U h => ?_
  have s : dom U \ dom (V.union (r.2.union W)) ⊆ (dom T \ dom (V.union W)) \ dom r.2 := fun z hz => by
    have := (reach_trial h).2 hz.1
    simp only [dom_union, Set.mem_sdiff, Set.mem_union] at hz this ⊢; tauto
  by_cases c : ∃ z ∈ dom T \ dom (V.union W), z ∈ dom r.2
  · obtain ⟨z, hz, hz'⟩ := id c
    rw [ind_pos c, add_comm, hid, hid, ← Set.encard_sdiff_singleton_add_one hz]
    have := Set.encard_le_encard (s.trans (Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.2 hz')))
    exact_mod_cast add_le_add_left this 1
  · rw [ind_neg c, zero_add, hid, hid]; exact_mod_cast Set.encard_le_encard (s.trans Set.sdiff_subset)
theorem trials_sum (n : ℕ) : ∑ m ∈ Finset.range n, ex ν (trials S x w i W m) T (fun W' U => hit S x ν w i V W' U) +
    ex ν (trials S x w i W n) T (hid V) ≤ hid V W T := by
  induction n with
  | zero => simp [trials]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    refine le_trans (add_le_add_right ?_ _) ih
    simp only [trials, ex_bind, ex_map, ← ex_add]
    exact ex_mono fun _ _ _ => trial_count
theorem reach_trials {m} (h : Reach (trials S x w i W m) T W' T') (l : Le W T) :
    Le W' T' ∧ dom T' \ dom W' ⊆ dom T \ dom W := by
  induction m generalizing W' T' with
  | zero => obtain ⟨rfl, rfl⟩ := h; exact ⟨l, le_rfl⟩
  | succ m ih =>
    obtain ⟨W₁, U, h', k'⟩ := reach_bind h; obtain ⟨r, k, rfl⟩ := reach_map k'
    obtain ⟨h1, h2⟩ := ih h'; obtain ⟨k1, k2⟩ := reach_trial k
    refine ⟨k1.union (h1.trans k.le), fun z hz => h2 ?_⟩
    have := k2 hz.1
    simp only [dom_union, Set.mem_sdiff, Set.mem_union] at hz this ⊢; tauto
variable {M : ℕ} [NeZero M]
theorem reach_predict {r} (h : Reach (predict S x M w i W) T r T') (l : Le W T) :
    Le r.1 T' ∧ Le r.2.2 T' ∧ dom T' \ (dom r.2.2 ∪ dom r.1) ⊆ dom T \ dom W := by
  obtain ⟨m, U, h, k⟩ := reach_bind h; obtain rfl := (reach_sample.1 h).2
  obtain ⟨W₁, U₁, h', k'⟩ := reach_bind k; obtain ⟨r, k'', rfl⟩ := reach_map k'
  obtain ⟨h1, h2⟩ := reach_trials h' l; obtain ⟨k1, k2⟩ := reach_trial k''
  refine ⟨h1.trans k''.le, k1, fun z hz => h2 ?_⟩
  have := k2 hz.1
  simp only [Set.mem_sdiff, Set.mem_union] at hz this ⊢; tauto
theorem predict_le (y) (l : Le W T) (l' : Le V T) {h : ℕ} (s : (dom T \ dom (V.union W)).encard ≤ h) :
    ex ν (predict S x M w i W) T (fun r _ => ind (r.2.1 ≠ y)) ≤
      ex ν (predict S x M w i W) T (fun r _ => loss S x ν w i (V.union r.1) y) + h / M := by
  simp only [predict, ex_bind, ex_sample, ex_map, ex_const]
  refine (mean_mono _ fun m _ => (ex_mono fun W' U r =>
    trial_le (V := V) y ((l'.trans r.le).union (reach_trials r l).1)).trans ex_add.le).trans ?_
  rw [mean_add]
  refine add_le_add_right ?_ _
  rw [mean_unif, Fintype.card_fin, Fin.sum_univ_eq_sum_range
    (fun m => ex ν (trials S x w i W m) T fun W' U => hit S x ν w i V W' U)]
  refine ENNReal.div_le_div_right (le_self_add.trans ((trials_sum M).trans ?_)) _
  rw [hid]; exact_mod_cast s

/-! ## Counts -/
variable {K E v : ℕ}
theorem asks_replay (h : Counts S a K E v) (pk k) (i : ℕ) : Asks (replay S x a pk k i) (i * E) := by
  induction i with
  | zero => trivial
  | succ i ih => exact ih.bind_le (fun _ => (h.2.2.1 ..).map) (by rw [Nat.succ_mul])
theorem Counts.guess (h : Counts S a K E v) (c) : Asks (guess S x c i) E := h.2.1 ..
theorem asks_trial {e : ℕ} (h : ∀ c, Asks (guess S x c i) e) : Asks (trial S x w i) e := fun c => ((h c).helped _).noted
theorem asks_trials {e : ℕ} (h : ∀ c, Asks (guess S x c i) e) (m : ℕ) : Asks (trials S x w i W m) (m * e) := by
  induction m with
  | zero => trivial
  | succ m ih => exact ih.bind_le (fun _ => (asks_trial h).map) (by rw [Nat.succ_mul])
theorem asks_predict {e : ℕ} (h : ∀ c, Asks (guess S x c i) e) : Asks (predict S x M w i W) (M * e) := fun m =>
  (asks_trials h m).bind_le (fun _ => (asks_trial h).map) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ m.2)
end Vrf.Hash.KeyGen
