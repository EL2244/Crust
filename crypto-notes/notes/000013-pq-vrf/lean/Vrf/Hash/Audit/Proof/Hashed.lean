import Vrf.Hash.Audit.Proof.Deadline
/-! The salt as the hash of the heads. The owner is given the whole tree at each such hash. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Vrf.Core Function
open scoped ENNReal
variable {X Msg α : Type} {k : Kind} (e : Pt k Node Msg ↪ X)
abbrev Keys (k : Kind) := List (k.Heads × Node × Half)
/-- Answers a call, and builds the tree at the first hash of some heads. -/
def give (x : X) (K : Keys k) : Prog X (Nodes X) (Node × Keys k) := call x >>= fun y =>
  if t : ∃ v, e (.heads v) = x ∧ ∀ κ ∈ K, κ.1 ≠ v then (fun r => (y, (t.choose, y, r) :: K)) <$> root (th (oracle e) y) join k.h t.choose
  else pure (y, K)
/-- Two different openings of the narrow tree of v. -/
def judge (a : Str k.own × k.Heads × Fork k) (K : Keys k) : Prog X (Nodes X) Prop :=
  if t : ∃ κ ∈ K, κ.1 = a.2.1 then do
    let y ← head (oracle e) a.1 a.2.2.1 a.2.2.2.1.1; let y' ← head (oracle e) a.1 a.2.2.1 a.2.2.2.2.1
    let u ← accepts (th (oracle e) t.choose.2.1) join k.h t.choose.2.2 a.2.2.1.1 (y, a.2.2.2.1.2)
    let u' ← accepts (th (oracle e) t.choose.2.1) join k.h t.choose.2.2 a.2.2.1.1 (y', a.2.2.2.2.2)
    pure (u ∧ u' ∧ (y, a.2.2.2.1.2) ≠ (y', a.2.2.2.2.2))
  else pure False
def shown (A : Prog X (Nodes X) (Str k.own × k.Heads × Fork k)) := A >>= fun a => oracle e (.heads a.2.1) >>= fun _ => pure a
def given (A : Prog X (Nodes X) (Str k.own × k.Heads × Fork k)) := (shown e A).serve (give e) [] >>= fun r => judge e r.1 r.2

section Fixed
variable (g : X → Node)
def Right (K : Keys k) : Prop := ∀ κ ∈ K, κ.2.1 = g (e (.heads κ.1)) ∧ κ.2.2 = root (M := Id) (nar (fun p => g (e p)) κ.2.1) join k.h κ.1
theorem fixed_give (x K) : ∃ K', fixed g (give e x K) = .pure (g x, K') ∧ (Right e g K → Right e g K') ∧
    ∀ v, e (.heads v) = x → ∃ κ ∈ K', κ.1 = v := by
  refine (Classical.em (∃ v, e (.heads v) = x ∧ ∀ κ ∈ K, κ.1 ≠ v)).elim (fun t => ⟨(t.choose, g x,
    root (M := Id) (nar (fun p => g (e p)) (g x)) join k.h t.choose) :: K, ?_, fun h κ m => ?_, fun v q => ⟨_, List.mem_cons_self, ?_⟩⟩)
    fun t => ⟨K, (congrArg (fixed g) (dif_neg t)), id, fun v q => by_contra fun n => t ⟨v, q, fun κ m c => n ⟨κ, m, c⟩⟩⟩
  · refine (congrArg (fixed g) (dif_pos t)).trans ?_
    rw [fixed_map, sim_root _ (sim_th _ (sim_oracle e g) _), PMF.pure_map]; rfl
  · rcases List.mem_cons.1 m with rfl | m; exacts [⟨by rw [t.choose_spec.1], rfl⟩, h κ m]
  · exact Pt.heads.inj (e.injective (t.choose_spec.1.trans q.symm))
theorem fixed_served (p : Prog X (Nodes X) α) (K) : (fixed g (p.serve (give e) K)).map Prod.fst = fixed g p := by
  induction p generalizing K with
  | ret a => exact PMF.pure_map ..
  | draw q f ih => simp only [Prog.serve, fixed, PMF.map_bind, ih]
  | ask x f ih =>
    obtain ⟨K', h, -⟩ := fixed_give e g x K
    exact (congrArg _ ((fixed_bind g (give e x K) _).trans (by rw [h, PMF.pure_bind]))).trans (ih _ K')
end Fixed
def toClash := finally' (X := X) fun a : Str k.own × k.Heads × Fork k => clash e a.1 a.2.2
theorem hashed_le (A) {E} (hE : Quantum.Tabled E All) :
    forksHashed e E A ≤ collision E (oracle e) ((toClash e).run (fun _ => A) ()) + E.Pr (given e A) := tabled_le₂ hE fun g => by
  have H := sim_oracle e g
  rw [fixed_collision, toClash, run_finally, given, shown, serve_seq]
  simp only [fixed_bind, PMF.bind_bind]
  rw [← fixed_served e g A []]
  simp only [PMF.bind_map, ← mean_ind_true, mean_bind, ← mean_add]
  refine mean_mono _ fun ⟨⟨ρ, v, f⟩, K⟩ m => ?_
  obtain ⟨K', h, r, n⟩ := fixed_give e g (e (.heads v)) K
  have r := r (fixed_serve_inv (Inv := Right e g) (fun x K a y hy => by
    obtain ⟨K', h, b, -⟩ := fixed_give e g x K
    rw [h] at hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact b a) A [] nofun _ m)
  have t := n v rfl
  simp only [comp, oracle, serve_seq, serve_call, serve_pure, fixed_bind, h, PMF.pure_bind, mean_pure, fixed_pure, judge, dif_pos t, clash]
  rw [fixed_compare _ (sim_head _ (sim_logged e g) _ _ _) (sim_head _ (sim_logged e g) _ _ _)]
  simp only [show ∀ x, fixed g (call x) = PMF.pure (g x) from fun _ => rfl, show ∀ a b c, fixed g _ = _ from sim_audit _ H,
    show ∀ a b, fixed g _ = _ from sim_forked _ H, show ∀ a b c, fixed g _ = _ from sim_head _ H, PMF.pure_bind, mean_pure,
    show ∀ s a b c, fixed g _ = _ from fun s => sim_accepts _ (sim_th _ H s) join k.h]
  refine (ind_mono fun ⟨a, b, d⟩ => ?_).trans (ind_or_le ..)
  obtain ⟨r₁, r₂⟩ := r _ t.choose_spec.1
  rw [r₂, r₁, t.choose_spec.2, accepts_iff, accepts_iff]
  refine or_iff_not_imp_right.2 fun q => ?_
  obtain ⟨q₁, q₂⟩ := Prod.mk.inj (not_not.1 fun w => q ⟨(opens_iff ..).1 a, (opens_iff ..).1 b, w⟩)
  obtain ⟨w, hw, hc, -⟩ := (meet_head (fun p => g (e p)) ρ f.1 f.2.1.1 f.2.2.1).collides (by rw [head_fst, head_fst]; exact q₁)
    fun t => d (Prod.ext t q₂)
  exact getD_collides hw hc

abbrev at' (s : Node) (z : Addr × Node) : X := e (.narrow s z.1 z.2)
abbrev Bad (K : Keys k) (T : Tb X Node) : Prop := (∃ κ ∈ K, ∃ κ' ∈ K, κ.2.1 = κ'.2.1 ∧ κ.2.2 ≠ κ'.2.2) ∨
  ∃ s r, (∃ v, (v, s, r) ∈ K) ∧ Split join k.h (seen (at' e s) (cut 16 ·) T) r
def used (K : Keys k) (T : Tb X Node) : Set Node := {s | (∃ z, T (at' e s z) ≠ none) ∨ ∃ κ ∈ K, κ.2.1 = s}
theorem cut_le (n : Half) : mean (unif Node) (fun y => ind (cut 16 y = n)) ≤ .ofReal (1 / 2 ^ 128) := by
  have := le_of_spread (spread_cut 16 16) n; rwa [← mean_ind_eq, mean_map] at this
theorem bad_step (K x T) : mean (ro (fun _ => unif Node) x T) (fun y => ind (Bad e K y.2)) ≤ ind (Bad e K T) + .ofReal (1 / 2 ^ 128) :=
  split_step _ _ (e := at' e) (fun _ _ ⟨_, _⟩ ⟨_, _⟩ t => by cases e.injective t; exact ⟨rfl, rfl⟩) (fun _ => cut_le) (h_le k) _ _
    (fun n _ _ _ ⟨_, a⟩ ⟨_, b⟩ => by_contra fun d => n ⟨_, a, _, b, rfl, d⟩) x T
theorem judge_le (a K T) : mean (lawWith (ro fun _ => unif Node) (judge e a K) T) (fun r => ind r.1) ≤
    ind (Bad e K T) + (2 * (k.L + k.h + 1) : ℕ) * .ofReal (1 / 2 ^ 128) := by
  unfold judge; split
  swap; · exact (mean_pure ..).le.trans (ind_false.le.trans zero_le)
  rename_i t
  refine le_trans (mean_mono _ fun y hy => ind_mono fun w => (?_ : Bad e K y.2)) ?_
  · obtain ⟨_, -, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨_, -, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨u, hu, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨v, hv, hy⟩ := mem_lawWith_seq.1 hy
    obtain rfl := mem_lawWith_pure.1 hy
    obtain ⟨g, ag⟩ := agree_fill v.2
    exact .inr ⟨_, _, ⟨_, t.choose_spec.1⟩, split_of_opens (opens_of_accepts _ (at' e _) _ hu w.1 (run_le _ (r := v) _ hv) ag)
      (opens_of_accepts _ (at' e _) _ hv w.2.1 (fun _ _ h => h) ag) w.2.2⟩
  · refine mean_lawWith_le_calls (o := All) (Ψ := fun T => ind (Bad e K T)) (Inv := fun _ _ => True) (c := All)
      (n := 2 * (k.L + k.h + 1)) (fun _ _ _ _ _ _ _ => trivial) (fun x T _ _ _ => by simpa using bad_step e K x T) ?_ ?_ trivial <;>
    exact Law.calls_mono (calls_seq (cost_head (Cost.calls _ All) (H := oracle e) (fun x => calls_call (R := Nodes X) All (e x)) _ _ _) fun _ =>
      calls_seq (cost_head (Cost.calls _ All) (H := oracle e) (fun x => calls_call (R := Nodes X) All (e x)) _ _ _) fun _ => calls_seq (calls_accepts (at' e _) _ ..) fun _ =>
        calls_seq (b := 0) (calls_accepts (at' e _) _ ..) fun _ => trivial) (by omega)
/-- What the tree under the salt s adds to the table. -/
theorem root_adds {s v T r} (hr : r ∈ (lawWith (ro fun _ => unif Node) (root (th (oracle e) s) join k.h v) T).support) :
    ∃ l : List (Addr × Node), (l.map Prod.fst).Nodup ∧ ∀ x y, r.2 x = some y → T x = some y ∨ ∃ z ∈ l, at' e s z = x := by
  obtain ⟨g, ag⟩ := agree_fill r.2
  exact ⟨_, nodup_points _ _ _ _ (h_le k), (sim_root (simRo _ (at' e s) g) (simRo_call _ (at' e s) _ g) join k.h v T r hr ag).2.2⟩
def Inv (N m : ℕ) (u : Keys k × Tb X Node) : Prop :=
  (used e u.1 u.2).encard + m ≤ N ∧ ∀ v, u.2 (e (.heads v)) ≠ none → ∃ κ ∈ u.1, κ.1 = v
theorem mem_give {x K T r} (hr : r ∈ (under (ro fun _ => unif Node) (give e) x (K, T)).support) :
    ∃ y ∈ (ro (fun _ => unif Node) x T).support, (r.2 = (K, y.2) ∧ ¬ ∃ v, e (.heads v) = x ∧ ∀ κ ∈ K, κ.1 ≠ v) ∨
      ∃ v w, e (.heads v) = x ∧ (∀ κ ∈ K, κ.1 ≠ v) ∧ r.2 = ((v, y.1, w.1) :: K, w.2) ∧
        w ∈ (lawWith (ro fun _ => unif Node) (root (th (oracle e) y.1) join k.h v) y.2).support := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨y, hy, hu⟩ := mem_lawWith_seq.1 hu
  rw [lawWith_call] at hy
  refine ⟨y, hy, ?_⟩
  split at hu
  · rename_i t
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hu
    exact .inr ⟨_, w, t.choose_spec.1, t.choose_spec.2, rfl, hw⟩
  · cases mem_lawWith_pure.1 hu; exact .inl ⟨rfl, ‹_›⟩
theorem give_inv {N x u n} (l : 1 ≤ n) (i : Inv e N n u) : ∀ r ∈ (under (ro fun _ => unif Node) (give e) x u).support, Inv e N (n - 1) r.2 := by
  intro r hr
  obtain ⟨y, hy, h⟩ := mem_give e hr
  have old {z} (t : y.2 z ≠ none) : u.2 z ≠ none ∨ z = x := or_iff_not_imp_right.2 fun c => by rwa [(mem_ro _ hy).1, update_of_ne c] at t
  have cnt {S : Set Node} {s} (a : S ⊆ insert s (used e u.1 u.2)) : S.encard + (n - 1 : ℕ) ≤ N := by
    refine le_trans ?_ i.1
    rw [show (n : ℕ∞) = 1 + (n - 1 : ℕ) by norm_cast; omega, ← add_assoc]
    gcongr; exact (Set.encard_le_encard a).trans (Set.encard_insert_le ..)
  rcases h with ⟨q, t⟩ | ⟨v, w, rfl, t, q, hw⟩ <;> rw [q]
  · refine ⟨cnt (s := if c : ∃ s z, at' e s z = x then c.choose else 0) ?_, fun v a => (old a).elim (i.2 v) fun c =>
      by_contra fun m => t ⟨v, c, fun κ a b => m ⟨κ, a, b⟩⟩⟩
    rintro s (⟨z, a⟩ | a); swap; · exact .inr (.inr a)
    refine (old a).symm.imp (fun c => ?_) fun c => .inl ⟨z, c⟩
    have c' : ∃ s z, at' e s z = x := ⟨s, z, c⟩
    rw [dif_pos c']
    exact (Pt.narrow.inj (e.injective (c.trans c'.choose_spec.choose_spec.symm))).1
  · obtain ⟨l, -, b⟩ := root_adds e hw
    have new {z} (a : w.2 z ≠ none) : (u.2 z ≠ none ∨ z = e (.heads v)) ∨ ∃ z', at' e y.1 z' = z := by
      obtain ⟨_, a⟩ := Option.ne_none_iff_exists'.1 a
      exact (b _ _ a).imp (fun c => old (by simp [c])) fun ⟨z, _, c⟩ => ⟨z, c⟩
    refine ⟨cnt (s := y.1) ?_, fun v' a => ?_⟩
    · rintro s (⟨z, a⟩ | ⟨κ, a, rfl⟩)
      · rcases new a with (c | c) | ⟨_, c⟩
        exacts [.inr (.inl ⟨z, c⟩), (by cases e.injective c), .inl (Pt.narrow.inj (e.injective c)).1.symm]
      · rcases List.mem_cons.1 a with rfl | a; exacts [Or.inl rfl, Or.inr (.inr ⟨κ, a, rfl⟩)]
    · rcases new a with (c | c) | ⟨_, c⟩
      · obtain ⟨κ, a, c⟩ := i.2 _ c; exact ⟨κ, List.mem_cons_of_mem _ a, c⟩
      · cases e.injective c; exact ⟨_, List.mem_cons_self, rfl⟩
      · cases e.injective c
theorem give_le {N x u n} (i : Inv e N n u) : mean (under (ro fun _ => unif Node) (give e) x u) (fun r => ind (Bad e r.2.1 r.2.2)) ≤
    ind (Bad e u.1 u.2) + (.ofReal (1 / 2 ^ 128) + N * (Fintype.card Node : ℝ≥0∞)⁻¹) := by
  obtain ⟨K, T⟩ := u
  by_cases t : ∃ v, e (.heads v) = x ∧ ∀ κ ∈ K, κ.1 ≠ v
  swap
  · simp only [under, give, dif_neg t, mean_map, mean_lawWith_call_seq, mean_lawWith_pure]
    exact (bad_step e K x T).trans (by rw [← add_assoc]; exact le_self_add)
  by_cases bad : Bad e K T
  · rw [ind_pos bad]; exact (mean_ind_le_one ..).trans le_self_add
  have k₀ : T x = none := by_contra fun c => by
    obtain ⟨κ, a, b⟩ := i.2 t.choose (by rwa [t.choose_spec.1]); exact t.choose_spec.2 κ a b
  simp only [under, give, dif_pos t, mean_map, mean_lawWith_call_seq, mean_lawWith_map, ro_none _ k₀]
  refine le_trans (mean_mono _ fun y _ => mean_le _ fun w hw => ind_mono fun b => (?_ : y ∈ used e K T))
    ((mean_ind_mem_le _ (fun a => (unif_apply a).le) _ N (le_self_add.trans i.1)).trans (le_add_self.trans le_add_self))
  by_contra n
  obtain ⟨l, nd, add⟩ := root_adds e hw
  have old {s z v} (a : w.2 (at' e s z) = some v) : T (at' e s z) = some v ∨ (s = y ∧ z ∈ l) :=
    (add _ _ a).imp (fun c => by rwa [update_of_ne fun q => by cases e.injective (t.choose_spec.1.trans q.symm)] at c)
      fun ⟨⟨_, _⟩, m, c⟩ => by cases e.injective c; exact ⟨rfl, m⟩
  rcases b with ⟨κ, a, κ', a', c, d⟩ | ⟨s, r, ⟨v, a⟩, sp⟩
  · rcases List.mem_cons.1 a with rfl | a <;> rcases List.mem_cons.1 a' with rfl | a'
    exacts [d rfl, n (.inr ⟨_, a', c.symm⟩), n (.inr ⟨_, a, c⟩), bad (.inl ⟨_, a, _, a', c, d⟩)]
  rcases List.mem_cons.1 a with a | a
  · cases a
    obtain ⟨l', j, x₁, x₂, m, d, -, q₁, q₂⟩ := sp
    obtain ⟨_, q₁, -⟩ := Option.map_eq_some_iff.1 q₁
    obtain ⟨_, q₂, -⟩ := Option.map_eq_some_iff.1 q₂
    have f {z v} (a : w.2 (at' e y z) = some v) : z ∈ l := ((old a).resolve_left fun c => n (.inl ⟨z, by simp [c]⟩)).2
    exact d (congrArg Prod.snd (List.inj_on_of_nodup_map nd (f q₁) (f q₂) rfl))
  · refine bad (.inr ⟨s, r, ⟨v, a⟩, split_new (t₀ := 0) (n₀ := r) (fun a' x' m q => .inl ?_) (fun ⟨l', j, c, d⟩ => ?_) sp⟩)
    · obtain ⟨_, q', rfl⟩ := Option.map_eq_some_iff.1 q
      rw [seen, (old q').resolve_right fun c => n (.inr ⟨_, a, c.1⟩)]; rfl
    · have := congrArg Fin.val c
      have b : 2 ^ (k.h - l') ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by have := h_le k; omega)
      simp only [addr, Fin.val_ofNat, Fin.val_zero] at this
      rw [Nat.mod_eq_of_lt (by have := d.valid.2; omega)] at this
      have := Nat.two_pow_pos (k.h - l'); omega
theorem hashed : Hashed := fun X Msg k e A q hA => by
  intro N
  have c := (rare_of e (c := toClash e) (fun _ => le_rfl) (adds_finally (n := 2 * k.L) fun a => Law.calls_mono (calls_compare _
    (cost_head _ (cost_logged e) _ _ _) (cost_head _ (cost_logged e) _ _ _)) (by omega))).1 (fun _ => A) q hA
  have hs : Law.Calls All (shown e A) (q + 1) := calls_seq hA fun _ => calls_seq (b := 0) (calls_call ..) fun _ => trivial
  have g : (rom X).Pr (given e A) ≤ (q + 1) * (1 / 2 ^ 128 + (q + 1) / 2 ^ 256) + 2 * (k.L + k.h + 1) / 2 ^ 128 := by
    refine Env.pr_le_ofReal _ (by positivity) ?_
    rw [Env.law_true]
    refine (mean_pure ..).le.trans ((mean_lawWith_seq ..).le.trans ((mean_mono _ fun r _ => judge_le e r.1.1 r.1.2 r.2).trans ?_))
    rw [mean_add_const]
    refine (add_le_add_left ((mean_lawWith_serve ..).le.trans (mean_lawWith_le_calls (o := All) (c := All)
      (Ψ := fun u => ind (Bad e u.1 u.2)) (Inv := Inv e (q + 1)) (fun x u _ l i => give_inv e l i)
      (δ := .ofReal (1 / 2 ^ 128) + (q + 1 : ℕ) * (Fintype.card Node : ℝ≥0∞)⁻¹)
      (fun x u _ _ i => (give_le e i).trans_eq (by rw [Bool.toNat_true, Nat.cast_one, one_mul])) hs hs ⟨by simp [used], by simp⟩)) _).trans (le_of_eq ?_)
    rw [ind_neg (by simp), zero_add, ← ENNReal.ofReal_natCast (Fintype.card _), card_str, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; push_cast; ring
  refine (hashed_le e A (tabled_rom X)).trans ((add_le_add c g).trans ?_)
  have a : (0 : ℝ) ≤ q := q.cast_nonneg
  have b : (0 : ℝ) ≤ k.L := Nat.cast_nonneg _
  have d : (0 : ℝ) ≤ k.h := Nat.cast_nonneg _
  simp only [N, birthday]; push_cast
  rw [← sub_nonneg]; ring_nf; positivity
end Vrf.Hash.Audit
