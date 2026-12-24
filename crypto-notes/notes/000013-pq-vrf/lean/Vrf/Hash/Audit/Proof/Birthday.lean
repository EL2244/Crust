import Vrf.Hash.Audit.Proof.Bias
import Vrf.Hash.Audit.Proof.Truncated
import Vrf.Hash.Bias.Witness.Grind
/-! Birthday searches against a salt that is known too early. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Vrf.Core Function
open Quantum.Textbook (Program pr random)
open Vrf.Hash.Bias (reads)
variable {X Msg ι α : Type}

/-- A bound for each list of values at some points. -/
theorem staged [Fintype ι] {pt : ι → X} (inj : Injective pt) {p : Program X Node α} {E : α → Prop} {c : ℝ}
    (h : ∀ (ω : ι → Node) F, (∀ i, F (pt i) = some (ω i)) → (∀ x, x ∉ Set.range pt → F x = none) →
      c ≤ pr (random (p.via (reads F))) E) : c ≤ pr (random p) E := by
  let spot (x : X) : Option ι := if h : ∃ i, pt i = x then some h.choose else none
  have hs i : spot (pt i) = some i := by
    have k : ∃ j, pt j = pt i := ⟨i, rfl⟩
    exact (dif_pos k).trans (congrArg some (inj k.choose_spec))
  have nm : Bias.Names spot := fun x x' i a b => by
    have e {z} (c : spot z = some i) : pt i = z := by
      simp only [spot] at c; split at c
      · cases c; exact Exists.choose_spec ‹∃ _, _›
      · cases c
    exact (e a).symm.trans (e b)
  rw [random, ← Bias.fill_all nm p fun _ _ _ => rfl]
  refine Bias.Witness.le_pr_bind fun ω => ?_
  rw [← Bias.lazy_reads]
  exact h ω _ (fun i => by rw [hs]; rfl) fun x n => by simp only [spot]; rw [dif_neg (show ¬ ∃ i, pt i = x from n)]; rfl
theorem clash_ge (a b q : ℕ) : 1 - Real.exp (-(q * (q - 1) / 2 ^ (8 * a + 1))) ≤
    pr (unif (Fin q → Str (a + b))) fun y => ¬ Injective fun i => cut a (y i) (Nat.le_add_right a b) := by
  rw [Bias.Witness.pr_not]
  linarith [(Bias.pr_le_iff (Real.exp_pos _).le).2 (apart_cut a b q)]
section
variable {h hh} (e : Pt (.table h hh) Half Msg ↪ X) (s : Half) (c : Fin (2 ^ h)) {q : ℕ} (x : Fin q ↪ Half)
theorem early_wins (g : X → Node) (t : ¬ Injective fun i => nar (fun p => g (e p)) s (addr h 0 c) (g (e (.wide (.leaf 0 (ix c) (x i)))))) :
    fixed g ((desk (oracle e) (forked (oracle e)) (.pure s)).run (early e s c x) ()) = .pure True := by
  have H := sim_oracle e g
  let y i := head (M := Id) (fun p => g (e p)) 0 (c, 0) (x i)
  have Y : fixed g (each q fun i => head (oracle e) 0 (c, 0) (x i)) = .pure y :=
    (sim_each _ fun i => sim_head _ H 0 (c, 0) (x i)).trans (congrArg _ (each_pure' _))
  have Z : fixed g (each q fun i => th (oracle e) s (addr h 0 c) (y i)) = .pure fun i => nar (fun p => g (e p)) s (addr h 0 c) (y i) :=
    (sim_each _ fun i => sim_th _ H ..).trans (congrArg _ (each_pure' _))
  have t : ∃ i j, i ≠ j ∧ nar (fun p => g (e p)) s (addr h 0 c) (y i) = nar (fun p => g (e p)) s (addr h 0 c) (y j) :=
    by_contra fun n => t fun i j u => by_contra fun d => n ⟨i, j, d, u⟩
  rw [desk, fixed_around _ g (t := fun s m => audit (M := Id) (fun p => g (e p)) m.1 m.2 s)
    (fun s m => by rw [fixed_map, sim_audit _ H, PMF.pure_map]), PMF.pure_bind]
  simp only [early, lawWith_seq]
  erw [law_play_left, Y]
  simp only [PMF.pure_map, PMF.pure_bind]
  erw [law_play_left, Z]
  simp only [PMF.pure_map, PMF.pure_bind, dif_pos t, lawWith_seq]
  erw [show ∀ m o, lawWith (play g s) (right (call (R := fun _ => Half) m)) o = .pure (s, o.or (some m)) from fun _ _ => PMF.pure_bind ..]
  rw [PMF.pure_bind]; erw [law_play_left]
  simp only [PMF.pure_bind, show ∀ s a b, fixed g _ = _ from fun s => sim_path _ (sim_th _ H s) join h, PMF.pure_map, lawWith_pure,
    Option.none_or, Option.elim, show ∀ a b, fixed g _ = _ from sim_forked _ H]
  have a := implied_path (nar (fun p => g (e p)) s) join h (fun _ => y t.choose) c
  obtain ⟨n, u⟩ := t.choose_spec.choose_spec
  exact congrArg _ (eq_true ⟨(opens_iff ..).2 ⟨path_length .., a⟩, (opens_iff ..).2 ⟨path_length ..,
    (congrArg (climbI _ 0 c · _) u.symm).trans a⟩, fun w => n (x.injective (Prod.mk.inj w).1)⟩)
theorem early_ge : 1 - Real.exp (-(q * (q - 1) / 2 ^ 129)) ≤ forks (oracle e) (rom X) (early e s c x) (.pure s) := by
  rw [forks, rom, Bias.env_pr]
  refine staged (pt := fun i => e (.wide (.leaf 0 (ix c) (x i)))) (fun i j t => by
    have := e.injective t; injection this with this; injection this with _ _ this; exact x.injective this) fun ω F yes no => ?_
  have nr (g : X → Node) (z) : (F (e (.narrow s (addr h 0 c) z))).getD (g (e (.narrow s (addr h 0 c) z))) = g (e (.narrow s (addr h 0 c) z)) := by
    rw [no _ fun ⟨_, t⟩ => by cases e.injective t]; rfl
  by_cases inj : Injective ω
  · refine (clash_ge 16 16 q).trans (Bias.Witness.random_ge (pt := fun i => e (.narrow s (addr h 0 c) (ω i)))
      (fun i j t => inj (by have := e.injective t; injection this)) fun g t => ⟨True, ?_, trivial⟩)
    rw [fixed_reads]; exact early_wins e s c x _ (by simp only [nar, yes, nr, Option.getD_some]; exact t)
  · refine le_trans (sub_le_self _ (Real.exp_pos _).le) ((le_of_eq ?_).trans
      (Bias.Witness.random_ge (ι := Empty) (pt := Empty.elim) (fun i => i.elim) (good := fun _ => True) fun g _ => ⟨True, ?_, trivial⟩))
    · simp [Bias.pr_mean]
    · rw [fixed_reads]
      exact early_wins e s c x _ fun t => inj fun i j u => t (by simp only [yes, Option.getD_some, u])
theorem early_calls : Law.Calls Sum.isLeft (early e s c x ()) (2 * q + 2 ^ (h + 1)) := by
  have c (p) : Law.Calls All (oracle e p) 1 := calls_call (R := Nodes X) All _
  refine Law.calls_mono (calls_seq (calls_left (cost_each (Cost.calls _ All) fun i => c _)) fun y =>
    calls_seq (b := 2 ^ (h + 1)) (calls_left (cost_each (Cost.calls _ All) fun i => Law.calls_map.2 (c _))) fun z => ?_) (by omega)
  split; swap; · trivial
  exact Law.calls_mono (calls_seq (b := 0) (calls_seq (a := 0) ⟨le_rfl, fun _ => trivial⟩ fun s => (calls_left
    ((Cost.calls (Nodes X) All).siblings (a := 1) (b := 1) (fun _ _ _ _ => Law.calls_map.2 (c _)) (fun _ => Law.calls_map.2 (c _)) _ _)))
    fun _ => trivial) (by rw [pow_succ]; omega)
end
theorem corrupt : Corrupt := fun _ _ _ _ e s c q x =>
  ⟨early_calls e s c x, early_ge e s c x, fun u => by linarith [early_ge e s c x, third (q := q) (by rw [u]; norm_num)]⟩

/-! ## The deadline -/
def Cost.plain (X Y : Type) : Cost (Prog X fun _ => Y) :=
  ⟨fun p n => Law.Plain All p n, fun _ => trivial, Law.Plain.bind, Law.Plain.mono⟩
section
variable {Y Acc B S In N : Type} {Th : Acc × B → Addr → In → Prog X (fun _ => Y) N} {lift : S ↪ In} {j : N × N ↪ In} {χ : PMF B} {h q₀ : ℕ}
theorem counted {β : Type} (g : X → Y) (b : B) {p : Prog X (fun _ => Y) α} {m} (pl : Law.Plain All p m) {a} (ha : fixed g p = .pure a)
    (n : ℕ) : ∃ n' ≤ n + m, ∀ f : α → Prog _ _ β, fixed g ((left p >>= f).serve (deadline Th lift j χ h q₀).host (some b, none, n)) =
      fixed g ((f a).serve (deadline Th lift j χ h q₀).host (some b, none, n')) := by
  induction p generalizing m n with
  | ret r =>
    obtain rfl : r = a := (PMF.mem_support_pure_iff ..).1 (ha ▸ (PMF.mem_support_pure_iff r r).2 rfl)
    exact ⟨n, by omega, fun _ => rfl⟩
  | draw => cases pl
  | ask x k ih => obtain ⟨n', l, u⟩ := ih _ (pl.2.2 (g x)) ha (n + 1); exact ⟨n', by have := pl.2.1; omega, u⟩
variable {q : ℕ} (a : Acc) (c : Fin (2 ^ h)) {p : List N} (x : Fin (q + 1) ↪ S)
  (pl : ∀ s a x, Law.Plain All (Th s a x) 1) (hp : p.length = h)
include pl hp
/-- The run after the beacon b. -/
theorem race_wins {k} (hk : race Th lift j a c p x () = .ask (.inr .beacon) k) (g : X → Y) {T : Acc × B → Addr → In → N}
    (hT : ∀ s a x, fixed g (Th s a x) = .pure (T s a x)) (b : B) (t : ¬ Injective fun i => T (a, b) (addr h 0 c) (lift (x i))) :
    let D := deadline Th lift j χ h (q + 1 + h)
    fixed g ((k b).serve D.host (some b, none, 0) >>= fun r => D.last r.1 r.2) = .pure True := by
  intro D
  cases hk
  let z i := T (a, b) (addr h 0 c) (lift (x i))
  have t : ∃ u : _ × _, u.1 ≠ u.2 ∧ z u.1 = z u.2 := by_contra fun n => t fun i k u => by_contra fun d => n ⟨(i, k), d, u⟩
  obtain ⟨n₁, l₁, e₁⟩ := counted (Th := Th) (lift := lift) (j := j) (χ := χ) (h := h) (q₀ := q + 1 + h) (β := Claim Acc S N h) g b
    (cost_each (Cost.plain ..) fun i => pl (a, b) (addr h 0 c) (lift (x i)))
    ((sim_each (Sim.fixed g) fun i => hT ..).trans (congrArg _ (each_pure' z))) 0
  obtain ⟨n₂, l₂, e₂⟩ := counted (Th := Th) (lift := lift) (j := j) (χ := χ) (h := h) (q₀ := q + 1 + h) (β := Claim Acc S N h) g b
    ((Cost.plain ..).climb (par := par (Th (a, b)) j h) (fun _ _ _ _ => pl ..) 0 c (z t.choose.1) p)
    ((Sim.fixed g).climb (par' := par (M := Id) (T (a, b)) j h) (fun _ _ _ _ => hT ..) ..) n₁
  rw [fixed_bind]
  refine (congrArg (PMF.bind · _) ((e₁ _).trans (by rw [dif_pos t]; exact e₂ _))).trans ((PMF.pure_bind ..).trans ?_)
  have A (π) : fixed g _ = _ := sim_accepts (Sim.fixed g) (hT (a, b)) j h
    (climb (par (M := Id) (T (a, b)) j h) 0 c (z t.choose.1) p) c π
  refine ((fixed_bind g (accepts ..) _).trans ((congrArg (PMF.bind · _) (A _)).trans ((PMF.pure_bind ..).trans
    ((fixed_bind g (accepts ..) _).trans ((congrArg (PMF.bind · _) (A _)).trans (PMF.pure_bind ..)))))).trans
    (congrArg PMF.pure (eq_true ?_))
  exact ⟨show n₂ ≤ _ by omega, (accepts_iff ..).2 ⟨hp, rfl⟩, (accepts_iff ..).2 ⟨hp,
    congrArg (climbI _ 0 c · _) t.choose_spec.2.symm⟩, fun w => t.choose_spec.1 (x.injective (Prod.mk.inj w).1)⟩
end
theorem raced : Raced := fun X Acc e a c p q x hp => by
  intro Th A w
  have pl s a x : Law.Plain All (Th s a x) 1 := ⟨rfl, Nat.one_pos, fun _ => trivial⟩
  have ge : 1 - Real.exp (-((q + 1) * q / 2 ^ 193)) ≤ w := by
    simp only [w, rom, Bias.env_pr]
    refine Bias.Witness.le_pr_bind (p := unif Node) fun b => ?_
    refine le_trans (le_of_eq ?_) ((clash_ge 24 8 (q + 1)).trans (Bias.Witness.random_ge
      (pt := fun i => e ((a, b), addr 20 0 c, .inl (x i))) (fun i j t => x.injective (by simpa using e.injective t))
      fun g t => ⟨True, race_wins (χ := unif Node) a c x pl hp rfl g (fun _ _ _ => rfl) b t, trivial⟩))
    simp
  refine ⟨⟨Nat.zero_le _, fun b => ?_⟩, ge, fun u => le_trans ?_ ge⟩
  · have c₁ := cost_each (Cost.calls (Nodes X) All) (f := fun i => Th (a, b) (addr 20 0 c) (.inl (x i))) (a := 1) fun i => (pl (a, b) (addr 20 0 c) (.inl (x i))).calls
    have c₂ := (Cost.calls (Nodes X) All).climb (par := par (Th (a, b)) .inr 20) (a := 1) (fun _ _ _ _ => (pl ..).calls) 0 c (p := p)
    show Law.Calls _ (left _ >>= _) (q + 21)
    refine Law.calls_mono (calls_seq (b := 1 * p.length + 0) (calls_left c₁) fun z => ?_) (by simp [hp])
    exact calls_seq (calls_left (c₂ _)) fun _ => ⟨le_rfl, fun _ => trivial⟩
  · have : (q : ℝ) = 2 ^ 80 - 21 := by rw [eq_sub_iff_add_eq]; exact_mod_cast u
    have t : Real.exp (-((q + 1) * q / 2 ^ 193)) ≤ 1 - 1 / 2 ^ 34 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      exact le_trans (by rw [this]; norm_num) (Real.add_one_le_exp _)
    linarith
end Vrf.Hash.Audit
