import Common.Tools.Product
import Vrf.Hash.Bias.Main
import Vrf.Hash.Lottery.Proof.Round
import Vrf.Hash.Lottery.Proof.Tell
/-! # Forks and bias, from the bounds for chain trees -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum Quantum.Textbook Vrf.Hash.Bias
open scoped ENNReal
variable {X α ι Lab : Type}
theorem fixed_each {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {k : ℕ} {f : Fin k → Prog Z V α} {v : Fin k → α}
    (h : ∀ j, fixed g (f j) = .pure (v j)) : fixed g (each k f) = .pure v := by
  induction k with
  | zero => exact congrArg PMF.pure (Subsingleton.elim ..)
  | succ k ih =>
    rw [each_succ, fixed_seq, h, PMF.pure_bind, fixed_seq, ih fun j => h j.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem random_fun {Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype (X → Y)] (p : Program X Y α) :
    random p = (unif (X → Y)).bind fun H => fixed H p := by convert (randomFunction X Y α p).1
theorem fixed_sample {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
theorem late_le_add {K B Show : Type} (β : K → PMF B) (A : Owner X Node K B Show) {last last' : K × B → Show → Program X Node Prop}
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ f σ g, mean (fixed g (last f σ)) ind ≤ mean (fixed g (last' f σ)) ind + .ofReal ε) :
    late β last A ≤ late β last' A + ε := by
  rw [late, late, pr_mean, pr_mean]
  refine toReal_le_add_ofReal (mean_ind_ne_top _ _) hε ?_
  rw [← mean_add_const]
  refine random_le fun g => ?_
  simp only [fixed_seq, Common.mean_bind]
  refine mean_mono _ fun r _ => ?_
  rcases r with ⟨p, _ | f⟩
  · exact mean_mono _ fun _ _ => le_self_add
  · rw [mean_add_const]; exact h ..
namespace Terms
variable (T : Terms) (e : Point Node Node Draw ↪ X) {k : ℕ} (on : ι → Node × Node × Beacons) (l : Fin k → ι × T.Claim)
abbrev In := T.shape.Pos × Draw
def acceptedI (g : Fn) : List ((ι × ℕ) × Node) := (List.ofFn fun j => let c := l j; let u := on c.1
  Option.map ((c.1, c.2.1.val), ·) (T.verify (M := Id) g u.1 u.2.1 u.2.2 c.2.1 c.2.2.1 c.2.2.2)).reduceOption
theorem fixed_verify (H : X → Node) (pk a β t r π) :
    fixed H (T.verify (oracle e) pk a β t r π) = .pure (T.verify (M := Id) (H ∘ e) pk a β t r π) :=
  T.sim_verify (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) ..
theorem fixed_accepted (H : X → Node) : fixed H (T.accepted e on l) = .pure (T.acceptedI on l (H ∘ e)) := by
  rw [accepted, fixed_map, fixed_each H fun j => by rw [fixed_map, fixed_verify, PMF.pure_map], PMF.pure_map]; rfl
variable (f : ι → T.In → Lab)
def tells : Program X Node (List (Lab × Node)) := (fun v => (List.ofFn v).flatten) <$> each k fun j => let c := l j; let u := on c.1
  List.map (Prod.map (f c.1) id) <$> T.tell (oracle e) u.1 u.2.1 u.2.2 c.2.1 c.2.2.2
def tellsI (g : Fn) : List (Lab × Node) := (List.ofFn fun j => let c := l j; let u := on c.1
  (T.tellI g u.1 u.2.1 u.2.2 c.2.1 c.2.2.2).map (Prod.map (f c.1) id)).flatten
theorem fixed_tells (H : X → Node) : fixed H (T.tells e on l f) = .pure (T.tellsI on l f (H ∘ e)) := by
  rw [tells, fixed_map, fixed_each H fun j => by
    rw [fixed_map, show fixed H _ = _ from T.sim_tell (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) .., PMF.pure_map], PMF.pure_map]; rfl
theorem checks_tells {place : Lab → Option (Node × T.In)} (h : ∀ j v (s : State), s.slot < T.slots → let u := on (l j).1
    place (f (l j).1 (T.input u.2.1 u.2.2 v s)) = some (u.1, T.input u.2.1 u.2.2 v s)) :
    (chainPaths e T.shape).Checks (k * T.checks) place (T.tells e on l f) :=
  Paths.Checks.each fun j => T.checks_tell e _ (l j).2.1.2 (h j)
theorem tells_fit (g : Fn) (G : Lab → Node) (hG : ∀ z ∈ T.tellsI on l f g, G z.1 = z.2) {z} (hz : z ∈ T.acceptedI on l g) :
    z.1.2 < T.slots ∧ ∃ n, T.candidate (M := Id) (G ∘ f z.1.1) (on z.1.1).2.1 (on z.1.1).2.2 z.1.2 = some ⟨z.1.2, n, z.2⟩ := by
  obtain ⟨j, hj⟩ := (List.mem_ofFn' ..).1 (List.reduceOption_mem_iff.1 hz)
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hj
  exact ⟨(l j).2.1.2, T.tell_fits g hy _ fun u hu => hG (f (l j).1 u.1, u.2)
    (List.mem_flatten.2 ⟨_, (List.mem_ofFn' ..).2 ⟨j, rfl⟩, List.mem_map_of_mem hu⟩)⟩
theorem not_forked {out : T.In → Node} {a β} {L : List ((Unit × ℕ) × Node)}
    (h : ∀ z ∈ L, ∃ n, T.candidate (M := Id) out a β z.1.2 = some ⟨z.1.2, n, z.2⟩) : ¬ T.Forked L := by
  rintro (⟨t, y, y', a, b, c⟩ | ⟨w, hw⟩)
  · obtain ⟨n, x⟩ := h _ a; obtain ⟨n', x'⟩ := h _ b
    cases x.symm.trans x'; exact c rfl
  · have := T.few (w := w) (out := out) (a := a) (β := β) _ (Finset.nodup_toList ((L.map (·.1.2)).toFinset.filter (· / T.window = w))) fun t ht => by
      simp only [Finset.mem_toList, Finset.mem_filter, List.mem_toFinset, List.mem_map] at ht
      obtain ⟨⟨z, hz, rfl⟩, k⟩ := ht
      exact ⟨k, (h z hz).elim fun _ x => ⟨_, x⟩⟩
    rw [Finset.length_toList] at this; omega
/-- Schedules on a random function, one for each key. -/
theorem wholes_close (law : Law) {a : ℕ} (acc : Fin a → Node) (β : Beacons) [i : Fintype (Fin a × T.In → Node)] :
    statDist ((unif (Fin a × T.In → Node)).map fun G i => T.whole (fun x => G (i, x)) (acc i) β) (each a fun _ => T.lottery) ≤
      a * T.slots * T.slip := by
  have one (i) : statDist ((unif (T.In → Node)).map fun G => T.whole G (acc i) β) T.lottery ≤ T.slots * T.slip := by
    have := law T (acc i) β
    rw [random_fun] at this
    have e (G : T.In → Node) : fixed G (T.schedule (M := Program _ Node) call (acc i) β T.slots (T.start 0)) = .pure (T.whole G (acc i) β) :=
      T.sim_schedule (Sim.fixed G) (out := call) (out' := G) (fun _ => rfl) ..
    simp only [e] at this; exact this
  have : ((unif (Fin a × T.In → Node)).map fun G i => T.whole (fun x => G (i, x)) (acc i) β) =
      each a fun i => (unif (T.In → Node)).map fun G => T.whole G (acc i) β := by
    rw [← Subgaussian.pi_eq_each, Subgaussian.pi_map, Subgaussian.pi_eq_each, ← unif_pi, ← unif_map_equiv (Equiv.curry (Fin a) T.In Node), PMF.map_comp]
    rfl
  rw [this]
  exact (statDist_each ..).trans ((Finset.sum_le_sum fun i _ => one i).trans_eq (by simp [mul_assoc]))
end Terms
theorem noFork : NoFork := fun X T e k => by
  let V (σ : (Node × Node × Beacons) × (Fin k → Unit × T.Claim)) := T.tells e (fun _ => σ.1) σ.2 fun _ x => (σ.1.1, x)
  let W (_ : Node) (L : List (T.In × Node)) := ¬ ∃ G : T.In → Node, ∀ z ∈ L, G z.1 = z.2
  have b := Bias.main.1 X Node Node T.In _ (chainPaths e T.shape) V W (k * T.checks) _ 0 (chainPaths_ok e _)
    (fun σ => T.checks_tells e _ _ _ fun _ _ _ _ => rfl) le_rfl
    fun pk => ⟨fun h => h ⟨default, nofun⟩, (pr_false _ fun G ⟨w, a, b⟩ => a ⟨G, b⟩).le⟩
  have le A : T.forks e k A ≤ shows V W A := by
    refine pr_le_of (random_le fun g => ?_)
    simp only [fixed_seq, Common.mean_bind, V, T.fixed_accepted, T.fixed_tells, mean_pure]
    refine mean_mono _ fun σ _ => ind_mono fun h => ⟨σ.1.1, (T.tellsI (fun _ => σ.1) σ.2 (fun _ x => x) (g ∘ e)), fun ⟨G, hG⟩ => ?_, fun z hz => ?_⟩
    · exact T.not_forked (fun z hz => (T.tells_fit _ _ _ _ G hG hz).2) h
    · obtain ⟨_, x, y⟩ := List.mem_flatten.1 hz
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' ..).1 x
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 y
      exact List.mem_flatten.2 ⟨_, (List.mem_ofFn' ..).2 ⟨j, rfl⟩, List.mem_map_of_mem hu⟩
  rw [← three] at b
  refine ⟨fun A q h => (le A).trans ((b.1 A q h).trans_eq ?_), fun A q d n h => (le _).trans ((b.2 A q d n h).trans_eq ?_)⟩ <;>
  · push_cast; ring
theorem unbiased (law : Law) : Unbiased := fun X N T e a k χ W μ h0 hμ => by
  let Inj (f : Terms.Entry a N × Beacons) := Function.Injective f.1.1
  let on (f : Terms.Entry a N × Beacons) (i : Fin a) := ((f.1.1 i).1, (f.1.1 i).2, f.2)
  let place (f : Terms.Entry a N × Beacons) (x : Fin a × T.In) : Option (Node × T.In) :=
    if Inj f ∧ x.2.2.account = (f.1.1 x.1).2 ∧ x.2.2.epoch.val < T.slots / T.epoch ∧ f.2 x.2.2.epoch = x.2.2.beacon then
      some ((f.1.1 x.1).1, x.2) else none
  have pl {f x u} (h : u ∈ place f x) : (Inj f ∧ x.2.2.account = (f.1.1 x.1).2 ∧ x.2.2.epoch.val < T.slots / T.epoch ∧
      f.2 x.2.2.epoch = x.2.2.beacon) ∧ u = ((f.1.1 x.1).1, x.2) := by simpa [place, eq_comm (a := u)] using h
  let V f (σ : Fin k → Fin a × T.Claim) := if Inj f then T.tells e (on f) σ Prod.mk else pure []
  let W' f (L : List ((Fin a × T.In) × Node)) := Inj f ∧ ∃ w, W f w ∧ ∀ G : Fin a × T.In → Node, (∀ z ∈ L, G z.1 = z.2) →
    ∀ z ∈ w, ∃ n, ⟨z.1.2, n, z.2⟩ ∈ T.whole (fun x => G (z.1.1, x)) (f.1.1 z.1.1).2 f.2
  have b := Bias.main.2.1 X Node Node T.In _ _ _ _ (chainPaths e T.shape) χ place V W' (k * T.checks) a _ μ (chainPaths_ok e _)
    (fun f σ => ?_) (fun f x x' u h h' => ?_)
    (fun f => ⟨Finset.univ.image fun i => (f.1 i).1, Finset.card_image_le.trans (by simp), fun b l u h => by simp [(pl h).2]⟩)
    (fun f u => ?_) h0
  · have l1 A : T.steers e χ W k A ≤ Bias.steers χ V W' A := by
      unfold Terms.steers Terms.steersWith Bias.steers
      refine late_le χ A fun f σ g => ?_
      by_cases h : Inj f
      · simp only [V, if_pos h, fixed_map, T.fixed_accepted, T.fixed_tells, PMF.pure_map, mean_pure]
        refine ind_mono ?_
        rintro ⟨w, ⟨_, a⟩, b⟩
        refine ⟨T.tellsI (on f) σ Prod.mk (g ∘ e), ?_, List.Subset.refl _⟩
        refine ⟨h, w, a, fun G hG z hz => ?_⟩
        replace b : w ⊆ T.acceptedI (on f) σ (g ∘ e) := b
        obtain ⟨l, n, c⟩ := T.tells_fit (on f) σ Prod.mk (g ∘ e) G hG (b hz)
        exact ⟨n, ((T.candidate_whole l).1 c).1⟩
      · simp only [fixed_map, T.fixed_accepted, PMF.pure_map, mean_pure]
        exact (ind_neg fun ⟨_, ⟨x, _⟩, _⟩ => h x).le.trans zero_le
    have l2 A : Bias.allowed χ W' A ≤ T.allowed (X := X) χ W (Show := Fin k → Fin a × T.Claim) A + a * T.slots * T.slip := by
        unfold Terms.allowed Bias.allowed
        refine late_le_add χ A (by have := T.slip_nonneg; positivity) fun f σ g => ?_
        simp only [fixed_map, Common.mean_map, fixed_sample]
        generalize_proofs
        have := mean_le_add_excess _ _ (φ := fun L : Fin a → List Candidate => ind (Function.Injective f.1.1 ∧ ∃ w, W f w ∧
          ∀ z ∈ w, ∃ n, ⟨z.1.2, n, z.2⟩ ∈ L z.1.1)) (fun _ => ind_le_one _) |>.trans
          (add_le_add_right (excess_le_ofReal (T.wholes_close law (fun i => (f.1.1 i).2) f.2 (i := @Pi.instFintype _ _ (Classical.propDecidable <| · = ·) _ _))) _)
        rw [Common.mean_map] at this
        exact le_trans (mean_mono _ fun G _ => ind_mono fun ⟨L, ⟨x, w, y, z⟩, u⟩ => ⟨x, w, y, z G u⟩) this
    rw [← three] at b
    exact ⟨fun A q h => by simpa using (b.1 A q h).mono (l1 A) (l2 A), fun A q d n h => by simpa using (b.2 A q d n h).mono (l1 _) (l2 _)⟩
  · simp only [V]; split
    · refine T.checks_tells e _ _ _ fun j v s hs => if_pos ⟨‹_›, rfl, ?_⟩
      have : (ix (s.slot / T.epoch)).val = s.slot / T.epoch := Nat.mod_eq_of_lt ((T.epoch_small hs).trans_lt (by norm_num))
      exact ⟨this.trans_lt ((Nat.div_lt_iff_lt_mul T.epoch_pos).2 (by rwa [Nat.div_mul_cancel (T.cuts.2.1.trans T.cuts.1)])),
        congrArg f.2 this⟩
    · exact .nil
  · obtain ⟨⟨i, p, -⟩, rfl⟩ := pl h; obtain ⟨⟨-, p', -⟩, k⟩ := pl h'
    injection k with k1 k2
    exact Prod.ext (i (Prod.ext k1 (by rw [← p, ← p', k2]))) k2
  · by_cases c : u.2.2.epoch.val < T.slots / T.epoch
    · exact (pr_mono _ fun b ⟨l, h⟩ => by obtain ⟨x, rfl⟩ := pl h; exact x.2.2.2).trans (hμ f _ c u.2.2.beacon)
    · exact (pr_false _ fun b ⟨l, h⟩ => by obtain ⟨x, rfl⟩ := pl h; exact c x.2.2.1).trans_le h0
end Vrf.Hash.Lottery
