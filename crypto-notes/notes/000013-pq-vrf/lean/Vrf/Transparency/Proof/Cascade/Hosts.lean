import Vrf.Transparency.Statement.CascadePrivacy
import Vrf.Core.Proof.Many
import Vrf.Math.Tables
import Vrf.Math.Kernel
/-! # The cascade on fixed oracles: the real host, the host with random labels, and the step between them -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Vrf.Core Vrf.Math Function Vrf.Core.System
open Common hiding right
open scoped ENNReal
variable {Q J α β σ ι : Type} {R : Q → Type} {S : Scheme Q R} {N : ℕ} {asked : Bool}

/-! ## Tables -/
def put {Y : Type} (P : ι → Option Y) (z : ι) (y : Y) : ι → Option Y := @update _ _ (fun _ _ => propDecidable _) P z (some y)
@[simp] theorem put_self {Y : Type} (P : ι → Option Y) (z y) : put P z y z = some y := Core.Proof.up_self
theorem put_ne {Y : Type} {P : ι → Option Y} {z y z'} (h : z' ≠ z) : put P z y z' = P z' := Core.Proof.up_ne h
/-- One draw for a point, whatever the table. -/
theorem ro_eq {Y : Type} (μ : PMF Y) (z : ι) (P : ι → Option Y) :
    ro (fun _ => μ) z P = ((P z).elim μ .pure).map fun y => (y, put P z y) := by
  rcases h : P z with _ | y
  · rw [ro_none _ h]; rfl
  · have : put P z y = P := funext fun z' => by by_cases q : z' = z; exacts [by rw [q, put_self, h], put_ne q]
    simp only [ro_some _ h, Option.elim, PMF.pure_map, this]
theorem put_inl {Y ι' : Type} (W : ι ⊕ ι' → Option Y) (z y) : put W (.inl z) y ∘ .inl = put (W ∘ .inl) z y := funext fun z' => by
  by_cases q : z' = z
  · simp [q]
  · rw [put_ne q]; exact put_ne (by simpa using q)
theorem coupled_both {Rel : α → β → Prop} (p : PMF ι) {f : ι → α} {f' : ι → β} (h : ∀ a ∈ p.support, Rel (f a) (f' a)) :
    Coupled Rel 1 0 (p.map f) (p.map f') :=
  .of_joint (p.map fun a => (f a, f' a)) (PMF.map_comp ..) (PMF.map_comp ..) fun _ m => by
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact h a ha
/-- A potential that reads the budget. -/
theorem mean_le_budget {h : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} {Φ : ℕ → σ → ℝ≥0∞} {Ψ : σ → ℝ≥0∞} (z : ∀ n s, Ψ s ≤ Φ n s)
    (hh : ∀ x s n, (o x).toNat ≤ n → mean (h x s) (fun r => Φ (n - (o x).toNat) r.2) ≤ Φ n s) {p : Prog Q R α} {n : ℕ}
    (hp : Law.Calls o p n) (s : σ) : mean (lawWith h p s) (fun r => Ψ r.2) ≤ Φ n s := by
  induction p generalizing n s with
  | ret a => exact (mean_pure ..).trans_le (z ..)
  | draw d k ih => exact (mean_bind ..).trans_le (mean_le _ fun b m => ih b (hp b m) s)
  | ask x k ih => exact (mean_bind ..).trans_le ((mean_mono _ fun r _ => ih r.1 (hp.2 r.1) r.2).trans (hh x s n hp.1))

/-! ## Hosts -/
variable (tag : Fin N → S.PK → J) (μ : PMF S.In) (g : (x : Q) → R x) (k : Fin N → S.PK)
/-- The keys, answered by `h` on the fixed oracles, as code on `H` alone. -/
def flat {C Z Y : Type} {A : C → Type} (h : (c : C) → σ → Prog Q R (A c × σ)) :
    (c : C ⊕ Z) → σ → Prog Z (fun _ => Y) (Two A (fun _ => Y) c × σ)
  | .inl c, s => sample (fixed g (h c s))
  | .inr z, s => (·, s) <$> call (R := fun _ => Y) z
theorem fixed_aside_serve {C Z Y : Type} {A : C → Type} (μ : PMF Y) (g : (x : Q) → R x) (h : (c : C) → σ → Prog Q R (A c × σ))
    (p : Prog (C ⊕ Z) (Two A fun _ => Y) α) (s : σ) (P) (φ : α × σ → ℝ≥0∞) :
    mean (fixed g ((Prod.fst <$> p.serve (keeps fun _ => μ) P).serve h s)) φ =
      mean (lawWith (under (ro fun _ => μ) (flat g h)) p (s, P)) fun r => φ (r.1, r.2.1) := by
  induction p generalizing s P with
  | ret a => exact (mean_pure ..).trans (by simp only [lawWith, mean_pure])
  | draw d k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b s P).trans (mean_bind ..).symm)
  | ask c k ih =>
    rcases c with c | z
    · refine .trans (b := mean (fixed g (h c s >>= fun r => (Prod.fst <$> (k r.1).serve (keeps fun _ => μ) P).serve h r.2)) φ) rfl ?_
      simp only [fixed_seq, lawWith, mean_bind, ih, under, flat, mean_map, lawWith_sample]
    · simp only [lawWith, mean_bind, under, flat, mean_map, lawWith_map, lawWith_call, ← ih]
      change mean (fixed g ((((keeps (fun _ => μ) (.inr z) P).bind _).bind _).serve h s)) φ = _
      simp only [keeps]
      rcases e : P z with _ | v
      · rw [ro_none _ e, mean_map]; exact mean_bind ..
      · rw [ro_some _ e, mean_pure]; rfl
/-- The game from the state `s` of the keys. -/
abbrev world (h : (c : Q ⊕ (Keys S N asked).Ask) → σ → Prog Q R (Two R (Keys S N asked).Reply c × σ)) (hide : Bool) (c) (u) :=
  lawWith (under (ro fun _ => μ) (flat g h)) (back asked tag μ k hide c) u
theorem fixed_play (h : (c : Q ⊕ (Keys S N asked).Ask) → σ → Prog Q R (Two R (Keys S N asked).Reply c × σ)) (hide : Bool)
    (p : Prog _ (Back S N asked J) α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (fixed g ((aside (fun _ => μ) (p.via (back asked tag μ k hide))).serve h s)) φ =
      mean (lawWith (world tag μ g k h hide) p (s, fun _ => none)) fun r => φ (r.1, r.2.1) := by
  rw [aside, fixed_aside_serve, lawWith_via]

/-- The keys with their log, one table for `H` and the labels drawn for challenges, and the inputs of these. -/
abbrev Ghost (S : Scheme Q R) (N : ℕ) (asked : Bool) (J : Type) := (Keys S N asked).State × (Cell S J ⊕ ℕ → Option S.In) × List (Fin N × S.In)
def ghost : (c : _) → Ghost S N asked J → PMF (Back S N asked J c × Ghost S N asked J)
  | .inl (.inl c), u => (fixed g ((Keys S N asked).host c u.1)).map fun r => (r.1, r.2, u.2)
  | .inl (.inr z), u => ((u.2.1 (.inl z)).elim μ .pure).map fun y => (y, u.1, put u.2.1 (.inl z) y, u.2.2)
  | .inr e, u => μ.map fun y => (y, u.1, put u.2.1 (.inr u.2.2.length) y, e :: u.2.2)
theorem ghost_abs (abs : (Keys S N asked).State → σ) (h) (e : ∀ c s, (fun r => (r.1, abs r.2)) <$> (Keys S N asked).host c s = h c (abs s))
    (p : Prog _ (Back S N asked J) α) (u : Ghost S N asked J) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith (world tag μ g k h true) p (abs u.1, u.2.1 ∘ .inl)) (fun r => φ (r.1, r.2.1)) =
      mean (lawWith (ghost μ g) p u) fun r => φ (r.1, abs r.2.1) := by
  rw [← lawWith_abs (h := ghost μ g) (fun u => (abs u.1, u.2.1 ∘ .inl)) ?_ p u, mean_map]
  rintro ((c | z) | c) u <;> simp only [ghost, world, back, lawWith_call, under, flat, PMF.map_comp, lawWith_sample, lawWith_map, if_true]
  · rw [← e, fixed_map, PMF.map_comp]; rfl
  · rw [ro_eq, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun y => by simp only [comp, put_inl])
  · exact congrArg (PMF.map · _) (funext fun y => congrArg (y, abs u.1, ·) (funext fun z => put_ne Sum.inl_ne_inr))
def bare (s : (Keys S N asked).State) := (s.1, s.2.1)
theorem bare_host (c s) : (fun r => (r.1, bare r.2)) <$> (Keys S N asked).host c s = (Keys S N asked).bare.host c (bare s) := by
  rcases c with x | e | a | p <;> exact Functor.map_map ..

/-! ## Values -/
variable (sk : Fin N → S.SK)
def value (e : Fin N × S.In) : Option S.Out := Hop.eval g (S.eval (k e.1) (sk e.1) e.2)
def point (e : Fin N × S.In) : Cell S J := (tag e.1 (k e.1), e.2, value g k sk e)
/-- The public keys and the first secret keys. -/
def Held (s : (Fin N → S.PK) × (Fin N → S.SK × S.SK)) : Prop := s.1 = k ∧ ∀ j, (s.2 j).1 = sk j
variable {k sk}
theorem held_host {s} (h : Held k sk (bare s)) (c) : Leaves (fun r => Held k sk (bare r.2)) ((Keys S N asked).host c s) := by
  rcases c with x | e | (⟨i, x, a⟩ | i) | p
  · exact fun _ => h
  · exact Hop.leaves_map _ fun _ => h
  · refine Hop.leaves_bind (P := fun r => ∀ j, (r.2 j).1 = sk j) (Hop.leaves_map _ fun r j => ?_) fun _ e => ⟨h.1, e⟩
    by_cases q : j = i
    · subst q; simpa [bare] using h.2 j
    · simpa [update_of_ne q, bare] using h.2 j
  · exact h
  · exact p.elim
theorem fixed_output (plain : ∀ pk k x, NoDraw (S.eval pk k x)) {s} (h : Held k sk s) (e) :
    fixed g ((Keys S N asked).output s.1 e s.2) = .pure (value g k sk e) := by
  rw [value, ← h.1, ← h.2]; exact Hop.fixed_eval g (plain ..)

/-! ## Equal until the point of a challenge is read -/
variable (k sk) in
def Bad (u : Ghost S N asked J) : Prop :=
  (∃ e ∈ u.2.2, u.2.1 (.inl (point tag g k sk e)) ≠ none) ∨ ¬ (u.2.2.map (point tag g k sk)).Nodup
theorem put_keeps {Y : Type} {P : ι → Option Y} {z} (h : P z ≠ none) (z' y) : put P z' y z ≠ none := by
  by_cases q : z = z'
  · simp [q]
  · rwa [put_ne q]
theorem until_bad (plain : ∀ pk k x, NoDraw (S.eval pk k x)) (p : Prog _ (Back S N asked J) α) {φ : α → ℝ≥0∞} (one : ∀ a, φ a ≤ 1)
    {s} (h : Held k sk (bare s)) :
    mean (lawWith (world tag μ g k (Keys S N asked).bare.host false) p (bare s, fun _ => none)) (fun r => φ r.1) ≤
      mean (lawWith (ghost μ g) p (s, fun _ => none, [])) fun r => φ r.1 + ind (Bad tag g k sk r.2) := by
  refine mean_lawWith_rel (Dead := fun _ => False) (Bad := Bad tag g k sk) (Rel := fun v u => v.1 = bare u.1 ∧ Held k sk v.1 ∧
    ∀ z ∉ u.2.2.map (point tag g k sk), v.2 z = u.2.1 (.inl z)) ?_ (fun _ _ => False.elim) ?_ (fun _ => one _) (fun _ => False.elim)
    (fun r b => by rw [ind_pos b]; exact le_add_self) (fun _ _ _ _ => le_self_add) p ⟨rfl, h, fun _ _ => rfl⟩
  · rintro ((c | z) | c) u b r m <;> obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    · exact b
    · exact b.imp_left fun ⟨e, m, b⟩ => ⟨e, m, put_keeps b _ _⟩
    · exact b.imp (fun ⟨e, m, b⟩ => ⟨e, .tail _ m, put_keeps b _ _⟩) (mt List.Nodup.of_cons)
  rintro ((c | z) | e) ⟨_, P⟩ u ⟨rfl, h, t⟩
  · simp only [world, back, lawWith_call, under, flat, lawWith_sample, PMF.map_comp, ghost, ← bare_host]
    erw [fixed_map, PMF.map_comp]
    exact coupled_both _ fun r m => .inr (.inr ⟨rfl, rfl, fixed_leaves g (held_host h c) r m, t⟩)
  · by_cases q : z ∈ u.2.2.map (point tag g k sk)
    · refine .of_forall _ fun r m _ => .inr (.inl (.inl ?_))
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 q
      exact ⟨e, he, by simp⟩
    simp only [world, back, lawWith_call, under, flat, lawWith_map, PMF.map_comp, ghost, ro_eq, show P z = _ from t z q]
    refine coupled_both _ fun y _ => .inr (.inr ⟨rfl, rfl, h, fun z' m => ?_⟩)
    by_cases w : z' = z
    · simp [w]
    · exact (put_ne w).trans ((t z' m).trans (put_ne (by simpa using w)).symm)
  · by_cases q : point tag g k sk e ∈ u.2.2.map (point tag g k sk) ∨ u.2.1 (.inl (point tag g k sk e)) ≠ none
    · refine .of_forall _ fun r m _ => .inr (.inl ?_)
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact q.elim (fun q => .inr fun n => (List.nodup_cons.1 n).1 q) fun q => .inl ⟨e, .head _, put_keeps q _ _⟩
    push Not at q
    have w : world tag μ g k (Keys S N asked).bare.host false (.inr e) (bare u.1, P) =
        μ.map fun y => (y, bare u.1, put P (point tag g k sk e) y) := by
      have := fixed_output (asked := asked) g plain h e
      simp only [world, back, step, ask, Bool.false_eq_true, if_false, Core.left, Core.right, via_call, lawWith_map, lawWith_seq, lawWith_call,
        under, flat, lawWith_sample, System.bare, fixed_map, this, PMF.pure_map, PMF.pure_bind, Option.elim, lawWith_pure, ro_eq]
      rw [show P (tag e.1 (k e.1), e.2, value g k sk e) = none from (t _ q.1).trans q.2]
      simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map]; rfl
    rw [w]
    refine coupled_both _ fun y _ => .inr (.inr ⟨rfl, rfl, h, fun z m => ?_⟩)
    simp only [List.map_cons, List.mem_cons, not_or] at m
    exact (put_ne m.1).trans ((t z m.2).trans (put_ne Sum.inl_ne_inr).symm)

/-! ## Collisions -/
def OneToOne {Y : Type} (W : ι → Option Y) : Prop := ∀ c c' y, W c = some y → W c' = some y → c = c'
/-- Each call keeps the table, or is marked and writes one new draw. -/
theorem birthday_of {Y : Type} {μ : PMF Y} {γ : ℝ≥0∞} (hγ : ∀ y, μ y ≤ γ) {h : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool}
    (tab : σ → ι → Option Y) (hh : ∀ x s, (∀ r ∈ (h x s).support, tab r.2 = tab s) ∨
      o x ∧ ∃ c f, h x s = μ.map f ∧ ∀ y, tab (f y).2 = put (tab s) c y) {p : Prog Q R α} {q : ℕ} (hp : Law.Calls o p q) {s}
    (e : tab s = fun _ => none) : mean (lawWith h p s) (fun r => ind (¬ OneToOne (tab r.2))) ≤ q.choose 2 * γ := by
  let size (W : ι → Option Y) : ℝ≥0∞ := ∑' c, ind (W c ≠ none)
  have step (W : ι → Option Y) (c n) : mean μ (fun y => ind (¬ OneToOne (put W c y)) +
      ((n : ℕ) * size (put W c y) + n.choose 2) * γ) ≤ ind (¬ OneToOne W) + ((n + 1 : ℕ) * size W + (n + 1).choose 2) * γ := by
    have grow (y) : size (put W c y) ≤ size W + 1 := by
      rw [← tsum_ite_eq c (fun _ => (1 : ℝ≥0∞)), ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun c' => ?_
      split_ifs with e
      exacts [(ind_le_one _).trans le_add_self, by rw [put_ne e, add_zero]]
    have hit (y) : ind (¬ OneToOne (put W c y)) ≤ ind (¬ OneToOne W) + ∑' c', ind (W c' = some y) := by
      by_cases e : ∃ c', W c' = some y
      · obtain ⟨c', e⟩ := e
        exact (ind_le_one _).trans (le_add_left (le_trans (by exact (ind_pos e).ge) (ENNReal.le_tsum c')))
      refine le_add_right (ind_mono (mt fun o a b v ha hb => ?_))
      by_cases qa : a = c <;> by_cases qb : b = c
      · rw [qa, qb]
      · rw [qa, put_self] at ha; rw [put_ne qb, ← ha] at hb; exact absurd ⟨_, hb⟩ e
      · rw [qb, put_self] at hb; rw [put_ne qa, ← hb] at ha; exact absurd ⟨_, ha⟩ e
      · rw [put_ne qa] at ha; rw [put_ne qb] at hb; exact o a b v ha hb
    have sum : mean μ (fun y => ∑' c', ind (W c' = some y)) ≤ size W * γ := by
      simp only [mean, ← ENNReal.tsum_mul_left, size, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine ENNReal.tsum_le_tsum fun c' => ?_
      rcases W c' with _ | v
      · simp [ind]
      · simpa [ind, eq_comm (a := v)] using hγ v
    calc _ ≤ mean μ fun y => (ind (¬ OneToOne W) + ∑' c', ind (W c' = some y)) + (n * (size W + 1) + n.choose 2) * γ :=
          mean_mono _ fun y _ => by gcongr; exacts [hit y, grow y]
      _ ≤ ind (¬ OneToOne W) + size W * γ + (n * (size W + 1) + n.choose 2) * γ := by
          rw [mean_add_const, mean_add, mean_const]; gcongr
      _ = _ := by rw [Nat.choose_succ_succ' n 1]; push_cast [Nat.choose_one_right]; ring
  refine (mean_le_budget (Φ := fun n u => ind (¬ OneToOne (tab u)) + (n * size (tab u) + n.choose 2) * γ)
    (Ψ := fun u => ind (¬ OneToOne (tab u))) (fun _ _ => le_self_add) (fun x s n l => ?_) hp _).trans (by simp [e, size, ind, OneToOne])
  rcases hh x s with e | ⟨m, c, f, e, w⟩
  · refine mean_le _ fun r m => ?_
    rw [e r m]; gcongr <;> exact Nat.sub_le ..
  · rw [m] at l ⊢
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l
    simp only [e, mean_map, w]; exact step ..
theorem hash_step {Y : Type} (μ : PMF Y) (W : ι → Option Y) (c) (f : Y → β) (tab : β → ι → Option Y) (w : ∀ y, tab (f y) = put W c y) :
    (∀ r ∈ (((W c).elim μ .pure).map f).support, tab r = W) ∨ ((W c).elim μ .pure).map f = μ.map f := by
  rcases e : W c with _ | y
  · exact .inr rfl
  · refine .inl fun r m => ?_
    obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m'
    exact (w _).trans (funext fun z' => by by_cases q : z' = c; exacts [by rw [q, put_self, e], put_ne q])
theorem birthday {γ : ℝ≥0∞} (hγ : ∀ y, μ y ≤ γ) {p : Prog _ (Back S N asked J) α} {q : ℕ} (hp : Law.Calls (hashes asked) p q) (s) :
    mean (lawWith (ghost μ g) p (s, fun _ => none, [])) (fun r => ind (¬ OneToOne r.2.2.1)) ≤ q.choose 2 * γ := by
  refine birthday_of hγ (fun u : Ghost S N asked J => u.2.1) ?_ hp rfl
  rintro ((c | z) | e) u
  · exact .inl fun r m => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rfl
  · exact (hash_step μ _ _ _ (fun r : _ × Ghost S N asked J => r.2.2.1) fun _ => rfl).imp_right fun e => ⟨rfl, _, _, e, fun _ => rfl⟩
  · exact .inr ⟨rfl, _, _, rfl, fun _ => rfl⟩
end Vrf.Transparency.Cascade
