import Vrf.Hash.Audit.Proof.Spoiled
import Vrf.Hash.Audit.Statement.Many
/-! Many registrations: a collision below the heads, or two openings of one narrow tree. -/
noncomputable section
namespace Vrf.Hash.Audit.Registry
open Classical Common Vrf.Core Function
open scoped ENNReal
variable {X Msg α : Type} {k : Kind} (e : Pt k Half Msg ↪ X)
abbrev Book (k : Kind) := List (k.Key Half)
def enter : (x : X ⊕ Str k.own × k.Heads) → Book k → Prog X (Nodes X) (Desk X k Half x × Book k) :=
  (registry (oracle e) (unif Half) fun _ _ => pure False).host
def played (win : k.Key Half → Fork k → Prog X (Nodes X) Prop) (A : Owner X k Half (ℕ × Fork k)) : Prog X (Nodes X) Prop :=
  (A ()).serve (enter e) [] >>= fun r => r.2[r.1.1]?.elim (pure False) (win · r.1.2)
def draws : (x : X ⊕ Str k.own × k.Heads) → List (Str k.own) → Prog X (Nodes X) (Desk X k Half x × List (Str k.own))
  | .inl x, l => (·, l) <$> call x
  | .inr m, l => (·, m.1 :: l) <$> sample (unif Half)
def clashAt (f : ℕ × Fork k) (l : List (Str k.own)) := l[f.1]?.elim (pure (.wide (.step 0), .wide (.step 0))) (clash e · f.2)
/-- The reduction to collisions draws the salts itself and builds no tree. -/
def toClashes : Quantum.Code Unit (Desk X k Half) (ℕ × Fork k) Unit (Nodes X) (Pt k Half Msg × Pt k Half Msg) :=
  ⟨List (Str k.own), fun _ => pure ((), []), draws, clashAt e⟩
theorem fixed_enter (g : X → Node) (p : Prog _ (Desk X k Half) α) (K : Book k) :
    (fixed g (p.serve (enter e) K)).map (fun r => (r.1, r.2.map (·.1))) = fixed g (p.serve draws (K.map (·.1))) := by
  induction p generalizing K with
  | ret a => exact PMF.pure_map ..
  | draw q f ih => simp only [Prog.serve, fixed, PMF.map_bind, ih]
  | ask x f ih =>
    rcases x with x | m
    · exact ih _ K
    · refine (PMF.map_bind ..).trans (congrArg (unif Half).bind (funext fun s => Eq.trans ?_
        (ih s (audit (M := Id) (fun p => g (e p)) m.1 m.2 s :: K))))
      refine congrArg _ ((fixed_bind g ((fun pk => (s, pk :: K)) <$> audit (oracle e) m.1 m.2 s) _).trans ?_)
      rw [fixed_map, sim_audit _ (sim_oracle e g), PMF.pure_map, PMF.pure_bind]
theorem many_le (A) {E} (hE : Quantum.Tabled E All) : E.Pr (played e (forked (oracle e)) A) ≤
    collision E (oracle e) ((toClashes e).run A ()) + E.Pr (played e (twoWays (oracle e)) A) := tabled_le₂ hE fun g => by
  have H := sim_oracle e g
  rw [fixed_collision, played, played,
    show (toClashes e).run A () = (A ()).serve draws (([] : Book k).map (·.1)) >>= fun r => clashAt e r.1 r.2 from rfl]
  simp only [fixed_bind, PMF.bind_bind]
  rw [← fixed_enter e g (A ()) []]
  simp only [PMF.bind_map, ← mean_ind_true, mean_bind, ← mean_add]
  refine mean_mono _ fun ⟨⟨i, f⟩, K⟩ _ => ?_
  simp only [comp, clashAt, List.getElem?_map]
  cases K[i]? with
  | none => exact (mean_pure ..).le.trans (ind_false.le.trans zero_le)
  | some pk =>
    simp only [Option.map_some, Option.elim, clash, twoWays, fixed_bind, fixed_pure]
    rw [fixed_compare _ (sim_head _ (sim_logged e g) _ _ _) (sim_head _ (sim_logged e g) _ _ _)]
    simp only [show ∀ a b, fixed g _ = _ from sim_forked _ H, show ∀ a b c, fixed g _ = _ from sim_head _ H, PMF.pure_bind, mean_pure,
      show ∀ s a b c, fixed g _ = _ from fun s => sim_accepts _ (sim_th _ H s) join k.h]
    refine (ind_mono fun ⟨a, b, d⟩ => ?_).trans (ind_or_le ..)
    rw [accepts_iff, accepts_iff]
    refine or_iff_not_imp_right.2 fun q => ?_
    obtain ⟨q₁, q₂⟩ := Prod.mk.inj (not_not.1 fun w => q ⟨(opens_iff ..).1 a, (opens_iff ..).1 b, w⟩)
    obtain ⟨w, hw, hc, -⟩ := (meet_head (fun p => g (e p)) pk.1 f.1 f.2.1.1 f.2.2.1).collides (by rw [head_fst, head_fst]; exact q₁)
      fun t => d (Prod.ext t q₂)
    exact getD_collides hw hc

abbrev Lost (K : Book k) (T : Tb X Node) : Prop := (∃ κ ∈ K, ∃ κ' ∈ K, κ.2.1 = κ'.2.1 ∧ κ.2.2 ≠ κ'.2.2) ∨
  ∃ s r, (∃ ρ, (ρ, s, r) ∈ K) ∧ Split join k.h (seen (spot e s) (cut 16 ·) T) r
theorem lost_step (K x T) : mean (ro (fun _ => unif Node) x T) (fun y => ind (Lost e K y.2)) ≤ ind (Lost e K T) + μ₁ :=
  split_step _ _ (e := spot e) (fun _ _ ⟨_, _⟩ ⟨_, _⟩ t => by cases e.injective t; exact ⟨rfl, rfl⟩) (fun _ => cut_le) (h_le k) _ _
    (fun n _ _ _ ⟨_, a⟩ ⟨_, b⟩ => by_contra fun d => n ⟨_, a, _, b, rfl, d⟩) x T
theorem twoWays_le {K : Book k} {pk} (m : pk ∈ K) (f T) :
    mean (lawWith (ro fun _ => unif Node) (twoWays (oracle e) pk f) T) (fun r => ind r.1) ≤
    ind (Lost e K T) + (2 * (k.L + k.h + 1) : ℕ) * μ₁ := by
  refine le_trans (mean_mono _ fun y hy => ind_mono fun w => (?_ : Lost e K y.2)) ?_
  · obtain ⟨_, -, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨_, -, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨u, hu, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨v, hv, hy⟩ := mem_lawWith_seq.1 hy
    obtain rfl := mem_lawWith_pure.1 hy
    obtain ⟨g, ag⟩ := agree_fill v.2
    exact .inr ⟨_, _, ⟨_, m⟩, split_of_opens (opens_of_accepts _ (spot e _) _ hu w.1 (run_le _ (r := v) _ hv) ag)
      (opens_of_accepts _ (spot e _) _ hv w.2.1 (fun _ _ h => h) ag) w.2.2⟩
  · have c (a b c) := cost_head (Cost.calls _ All) (H := oracle e) (fun x => calls_call (R := Nodes X) All (e x)) a b c
    refine mean_lawWith_le_calls (o := All) (Ψ := fun T => ind (Lost e K T)) (Inv := fun _ _ => True) (c := All)
      (n := 2 * (k.L + k.h + 1)) (fun _ _ _ _ _ _ _ => trivial) (fun x T _ _ _ => by simpa using lost_step e K x T) ?_ ?_ trivial <;>
    exact Law.calls_mono (calls_seq (c ..) fun _ => calls_seq (c ..) fun _ => calls_seq (calls_accepts (spot e _) _ ..) fun _ =>
      calls_seq (b := 0) (calls_accepts (spot e _) _ ..) fun _ => trivial) (by omega)
def salts (K : Book k) : Set Half := {s | ∃ κ ∈ K, κ.2.1 = s}
/-- What the owner has won, and what the registrations to come may cost. -/
def stake (n : ℕ) (u : Book k × Tb X Node) : ℝ≥0∞ :=
  ind (Lost e u.1 u.2) + (n - u.1.length : ℕ) * risk e (salts u.1) u.2 + rest n μ₁ u.1.length
theorem new_key (K : Book k) (ρ v T) :
    mean (unif Half) (fun s => mean (lawWith (ro fun _ => unif Node) (root (th (oracle e) s) join k.h v) T)
      fun r => ind (Lost e ((ρ, s, r.1) :: K) r.2)) ≤ ind (Lost e K T) + (risk e (salts K) T + K.length * μ₁) := by
  by_cases bad : Lost e K T
  · rw [ind_pos bad]; exact (mean_le _ fun _ _ => mean_ind_le_one ..).trans le_self_add
  refine le_add_left (le_trans (mean_mono _ fun s _ => ?_) ((mean_add _ _ fun s => ind (s ∈ salts K)).trans_le (add_le_add le_rfl
    (mean_ind_mem_le _ half_le _ _ ?_))))
  · by_cases n : s ∈ salts K
    · rw [ind_pos n]; exact (mean_ind_le_one ..).trans le_add_self
    rw [ind_pos n, one_mul]
    refine le_add_right (le_trans (mean_ind_mono _ fun r hr b => ?_) (tree_split e s v T))
    rcases b with ⟨κ, a, κ', a', c, d⟩ | ⟨s', r', ⟨ρ', a⟩, sp⟩
    · rcases List.mem_cons.1 a with rfl | a <;> rcases List.mem_cons.1 a' with rfl | a'
      exacts [(d rfl).elim, (n ⟨_, a', c.symm⟩).elim, (n ⟨_, a, c⟩).elim, (bad (.inl ⟨_, a, _, a', c, d⟩)).elim]
    rcases List.mem_cons.1 a with a | a
    · cases a; exact sp
    · refine (bad (.inr ⟨s', r', ⟨ρ', a⟩, ?_⟩)).elim
      rwa [show seen (spot e s') (cut 16 ·) r.2 = seen (spot e s') (cut 16 ·) T from funext₂ fun t w => by
        rw [seen, tree_other e hr fun c => n ⟨_, a, c⟩]; rfl] at sp
  · rw [show salts K = ↑(K.map (·.2.1)).toFinset from Set.ext fun s => by simp [salts], Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (List.toFinset_card_le _).trans (List.length_map _).le
theorem enter_le {n x u m} (l : (Sum.isRight x).toNat ≤ m) (i : u.1.length + m ≤ n) :
    mean (under (ro fun _ => unif Node) (enter e) x u) (fun r => stake e n r.2) ≤
      stake e n u + (Sum.isLeft x).toNat * (μ₁ + n * (μ₁ * (3 * μ₂))) := by
  obtain ⟨K, T⟩ := u
  rcases x with x | ⟨ρ, v⟩
  · simp only [under, enter, registry, mean_map, mean_lawWith_map, lawWith_call, stake, mean_add, mean_const, mean_mul,
      Sum.isLeft_inl, Bool.toNat_true, Nat.cast_one, one_mul]
    calc _ ≤ (ind (Lost e K T) + μ₁) + (n - K.length : ℕ) * (risk e (salts K) T + μ₁ * (3 * μ₂)) + rest n μ₁ K.length := by
          gcongr; exacts [lost_step e K x T, risk_step e _ x T]
      _ ≤ (ind (Lost e K T) + μ₁) + ((n - K.length : ℕ) * risk e (salts K) T + n * (μ₁ * (3 * μ₂))) + rest n μ₁ K.length := by
          rw [mul_add]; gcongr; exact Nat.sub_le ..
      _ = _ := by ring
  · have hn : K.length + 1 ≤ n := by simp at l i; omega
    simp only [under, enter, registry, audit, mean_map, mean_lawWith_sample_seq, mean_lawWith_map, stake, mean_add, mean_const,
      List.length_cons]
    refine le_add_right ((add_le_add_left (add_le_add (new_key e K ρ v T) (mean_le (c := (n - (K.length + 1) : ℕ) * risk e (salts K) T) _
      fun s _ => mean_le _ fun r hr => mul_le_mul_right (mean_mono _ fun s' _ => ?_) _)) _).trans (le_of_eq ?_))
    · by_cases c : s' ∈ salts ((ρ, s, r.1) :: K)
      · rw [ind_neg (not_not.2 c), zero_mul]; exact zero_le
      rw [ind_pos c, ind_pos fun ⟨κ, a, b⟩ => c ⟨κ, .tail _ a, b⟩, weight_congr e (tree_other e hr fun q => c ⟨_, .head _, q.symm⟩)]
    · rw [rest, rest, Finset.sum_eq_sum_Ico_succ_bot (a := K.length) hn, show n - K.length = n - (K.length + 1) + 1 by omega]
      push_cast; ring
theorem enter_inv {n x u m} (l : (Sum.isRight x).toNat ≤ m) (i : u.1.length + m ≤ n) :
    ∀ r ∈ (under (ro fun _ => unif Node) (enter e) x u).support, r.2.1.length + (m - (Sum.isRight x).toNat) ≤ n := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with x | ⟨ρ, v⟩
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hw; exact i
  · obtain ⟨y, -, hw⟩ := mem_lawWith_seq.1 hw
    obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hw
    simp at l ⊢; omega
theorem many : Many := fun X Msg k e A q n hq hn => by
  intro N b
  have c := (rare_of e (c := toClashes e) (o := Sum.isLeft) (fun _ => le_rfl) (adds_of (n := 2 * k.L) ?_ ?_ trivial ?_)).1 A q hq
  rotate_left
  · rintro (x | m) s h; exacts [⟨call x, plain_call _ rfl, rfl⟩, by cases h]
  · rintro (x | m) s h; exacts [absurd rfl h, fun _ _ => trivial]
  · intro f (l : List _)
    show Law.Calls All (l[f.1]?.elim _ _) _
    cases l[f.1]? with
    | none => trivial
    | some ρ => exact Law.calls_mono (calls_compare _ (cost_head _ (cost_logged e) _ _ _) (cost_head _ (cost_logged e) _ _ _)) (by omega)
  have g : (rom X).Pr (played e (twoWays (oracle e)) A) ≤
      n ^ 2 / 2 * (1 / 2 ^ 128) + q * (1 / 2 ^ 128 + n * (1 / 2 ^ 128 * (3 * (1 / 2 ^ 64)))) +
      (2 * (k.L + k.h + 1) : ℕ) * (1 / 2 ^ 128) := by
    refine Env.pr_le_ofReal _ (by positivity) ?_
    rw [Env.law_true]
    refine (mean_pure ..).le.trans ((mean_lawWith_seq ..).le.trans ((mean_mono _ (g' := fun r => stake e n (r.1.2, r.2) +
      (2 * (k.L + k.h + 1) : ℕ) * μ₁) fun r _ => ?_).trans ?_))
    · cases t : r.1.2[r.1.1.1]? with
      | none => exact (mean_pure ..).le.trans (ind_false.le.trans zero_le)
      | some pk => exact (twoWays_le e (List.mem_of_getElem? t) ..).trans (add_le_add_left (le_self_add.trans le_self_add) _)
    rw [mean_add_const]
    refine (add_le_add_left ((mean_lawWith_serve ..).le.trans (mean_lawWith_le_calls (o := Sum.isLeft) (c := Sum.isRight)
      (Ψ := stake e n) (Inv := fun m u => u.1.length + m ≤ n) (fun x u _ l i => enter_inv e l i)
      (fun x u _ l i => enter_le e l i) hq hn (by simp))) _).trans ?_
    have s : ((∑ i ∈ Finset.Ico 0 n, i : ℕ) : ℝ) ≤ n ^ 2 / 2 := by
      have := Finset.sum_range_id_mul_two n
      rw [← Finset.range_eq_Ico, le_div_iff₀ two_pos]
      exact_mod_cast this.le.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
    have z : risk e (salts ([] : Book k)) (fun _ => none) = 0 := by simp [risk, weight, load, held, Coll]
    simp only [stake, z, ind_neg (show ¬ Lost e [] _ by simp), mul_zero, zero_add, rest, List.length_nil]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_natCast (∑ _ ∈ _, _)]
    gcongr
  have g' : (rom X).Pr (played e (twoWays (oracle e)) A) ≤ b := g.trans (le_of_eq (by simp only [b, N]; push_cast; ring))
  refine ⟨g', (many_le e A (tabled_rom X)).trans ((add_comm ..).trans_le (add_le_add g' (c.trans ?_)))⟩
  have a : (0 : ℝ) ≤ q := q.cast_nonneg
  have b : (0 : ℝ) ≤ k.L := Nat.cast_nonneg _
  have d : (0 : ℝ) ≤ k.h := Nat.cast_nonneg _
  simp only [N, birthday]; push_cast
  rw [← sub_nonneg]; ring_nf; positivity
end Vrf.Hash.Audit.Registry
