import Vrf.Transparency.Statement.CascadeSimulator
import Vrf.Transparency.Proof.Cascade.Origins
/-! # One server for both worlds: it hides the last step of an insertion, and shows it when the name is opened -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Vrf.Core Vrf.Math Function Vrf.Core.System Vrf.Core.Proof
open Common hiding right
open scoped ENNReal
variable {Q J α β σ : Type} {R : Q → Type} {S : Scheme Q R} {N : ℕ} {asked : Bool}

inductive Extra (Z E Y : Type) | guess (z : Z) | hide (e : E) | tell (e : E) (y : Y)
abbrev Extra.Reply {Z E Y : Type} : Extra Z E Y → Type | .guess _ | .hide _ => Y | .tell .. => Unit
abbrev Mid (S : Scheme Q R) (N : ℕ) (asked : Bool) (J : Type) :
    ((Q ⊕ (Keys S N asked).Ask) ⊕ Cell S J) ⊕ Extra (Cell S J) (Fin N × S.In) S.In → Type := Two (Below S N asked J) Extra.Reply
variable (asked) (tag : Fin N → S.PK → J) (μ : PMF S.In) (g : (x : Q) → R x) (k : Fin N → S.PK) (sk : Fin N → S.SK)
def tell : List (S.In × Fin N × S.In) → Prog _ (Mid S N asked J) Unit
  | [] => pure ()
  | r :: l => do
    let s ← left (chain asked tag k none r.1 r.2.1)
    call (R := Mid S N asked J) (.inr (.tell (r.2.1, last r.1 s) r.2.2)); tell l
def mid : (c : Calls S N J) → Desk S.In N × List S.In → Prog _ (Mid S N asked J) (Reply S N c × Desk S.In N × List S.In)
  | .pass c, t => (·, t) <$> left (left (left (call c)))
  | .hash z, t => (·, t) <$> call (R := Mid S N asked J) (.inr (.guess z))
  | .insert x, t => if x ∈ t.1.named then pure (none, t) else if x ∈ t.1.looked ∨ t.1.gen ∈ t.1.stolen then
      (fun l => (some (last x l), { t.1 with named := x :: t.1.named }, t.2 ++ [last x l])) <$> left (chain asked tag k none x (t.1.gen + 1))
    else do
      let l ← left (chain asked tag k none x t.1.gen)
      (fun y : S.In => (some y, { t.1 with named := x :: t.1.named, secret := (x, t.1.gen, y) :: t.1.secret }, t.2 ++ [y])) <$>
        call (R := Mid S N asked J) (.inr (.hide (t.1.gen, last x l)))
  | .lookup x a, t => do
      tell asked tag k (t.1.secret.filter (·.1 = x))
      (fun l => (some l, { t.1 with looked := x :: t.1.looked, secret := t.1.secret.filter (·.1 ≠ x) }, t.2)) <$>
        left (chain asked tag k (some a) x (t.1.gen + 1))
  | .rotate a, t => if h : t.1.gen.val + 1 < N then (fun l => (some l, { t.1 with gen := ⟨_, h⟩, looked := [] }, l.map (·.1))) <$>
      left (t.2.mapM (step asked tag k (some a) ⟨_, h⟩)) else pure (none, t)
  | .steal j, t => if j ≤ t.1.gen then do
      tell asked tag k (t.1.secret.filter (·.2.1 = j))
      (·, { t.1 with stolen := j :: t.1.stolen, secret := t.1.secret.filter (·.2.1 ≠ j) }, t.2) <$> left (ask asked (.act (.corrupt j)))
    else pure (none, t)
  | .challenge .., t => pure (none, t)
def truly : (c : _) → Prog _ (Below S N asked J) (Mid S N asked J c)
  | .inl c => call c
  | .inr (.guess z) => right (call (R := fun _ => S.In) z)
  | .inr (.hide e) => (·.1) <$> step asked tag k none e.1 e.2
  | .inr (.tell ..) => pure ()
def feigned : (c : _) → (Cell S J → Option S.In) → Prog _ (Below S N asked J) (Mid S N asked J c × (Cell S J → Option S.In))
  | .inl c, set => (·, set) <$> patched asked set (call c)
  | .inr (.guess z), set => (·, set) <$> patched asked set (right (call (R := fun _ => S.In) z))
  | .inr (.hide _), set => (·, set) <$> sample μ
  | .inr (.tell e y), set => (fun v => ((), update set (tag e.1 (k e.1), e.2, v) (some y))) <$> ask asked (.output e)
variable {asked}
/-- The point names the value of a fresh entry. -/
def Names (s : (Keys S N asked).State) (z : Cell S J) : Prop := ∃ j, Fresh s.2.2 (j, z.2.1) ∧ value g k sk (j, z.2.1) = z.2.2
/-- The real table, with the log of the simulated world, and two flags: the worlds parted with no guess in time, and such a guess. -/
def shadow : (c : _) → Ghost S N asked J × Prop × Prop → PMF (Mid S N asked J c × Ghost S N asked J × Prop × Prop)
  | .inl (.inl c), u => (ghost μ g (.inl (.inl c)) u.1).map fun r => (r.1, r.2, u.2)
  | .inl (.inr z), u => (ghost μ g (.inl (.inr z)) u.1).map fun r =>
      (r.1, r.2, u.2.1 ∨ z ∈ u.1.2.2.map (point tag g k sk) ∧ ¬ u.2.2, u.2.2)
  | .inr (.guess z), u => (ghost μ g (.inl (.inr z)) u.1).map fun r =>
      (r.1, r.2, u.2.1 ∨ z ∈ u.1.2.2.map (point tag g k sk) ∧ ¬ (u.2.2 ∨ Names g k sk u.1.1 z), u.2.2 ∨ Names g k sk u.1.1 z)
  | .inr (.hide e), u => (ghost μ g (.inl (.inr (point tag g k sk e))) u.1).map fun r =>
      (r.1, (r.2.1, r.2.2.1, e :: u.1.2.2), u.2.1 ∨ u.1.2.1 (.inl (point tag g k sk e)) ≠ none ∧ ¬ u.2.2, u.2.2)
  | .inr (.tell e y), u => .pure ((), ((u.1.1.1, u.1.1.2.1, ⟨.output e, value g k sk e⟩ :: u.1.1.2.2), u.1.2.1,
      u.1.2.2.filter (point tag g k sk · ≠ point tag g k sk e)), u.2.1 ∨ u.1.2.1 (.inl (point tag g k sk e)) ≠ some y ∧ ¬ u.2.2, u.2.2)
def Hits (s : (Keys S N asked).State) : ((Q ⊕ (Keys S N asked).Ask) ⊕ Cell S J) ⊕ Extra (Cell S J) (Fin N × S.In) S.In → Prop
  | .inr (.guess z) => Names g k sk s z | _ => False
def bh (c : Q ⊕ (Keys S N asked).Ask) (s : (Keys S N asked).Pub × (Keys S N asked).σ) :
    Prog Q R (Two R (Keys S N asked).Reply c × (Keys S N asked).Pub × (Keys S N asked).σ) := (Keys S N asked).bare.host c s
theorem bh_eq (c s) : bh c (bare s) = (fun r => (r.1, bare r.2)) <$> (Keys S N asked).host c s := (bare_host c s).symm
abbrev logged := under (ro fun _ : Cell S J => μ) (flat g (Keys S N asked).host)
/-- The simulated world with the second flag. -/
def flagged (c) (v : ((Cell S J → Option S.In) × (Keys S N asked).State × (Cell S J → Option S.In)) × Prop) :=
  (under (logged μ g) (feigned asked tag μ k) c v.1).map fun r =>
    (r.1, r.2, v.2 ∨ Hits g k sk v.1.2.1 c)
variable {k sk} (plain : ∀ pk k x, NoDraw (S.eval pk k x))
theorem held_shadow (c) (u : Ghost S N asked J × Prop × Prop) (h : Held k sk (bare u.1.1)) :
    ∀ r ∈ (shadow tag μ g k sk c u).support, Held k sk (bare r.2.1.1) := by
  intro r m
  rcases c with (c | z) | z | e | ⟨e, y⟩
  case inr.tell => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
  all_goals obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m; obtain ⟨a, m'', rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
  exacts [fixed_leaves g (held_host h c) a m'', h, h, h]
include plain
theorem shadow_abs (p : Prog _ (Mid S N asked J) α) {u : Ghost S N asked J × Prop × Prop} (h : Held k sk (bare u.1.1)) (φ : α → ℝ≥0∞) :
    mean (lawWith (under (ro fun _ => μ) (flat g bh)) (p.via (truly asked tag k)) (bare u.1.1, u.1.2.1 ∘ .inl))
      (fun r => φ r.1) = mean (lawWith (shadow tag μ g k sk) p u) fun r => φ r.1 := by
  rw [lawWith_via]
  refine (congrArg (mean · _) (lawWith_abs_inv (h := shadow tag μ g k sk) (fun u => (bare u.1.1, u.1.2.1 ∘ .inl))
    (held_shadow tag μ g) ?_ p h).symm).trans (mean_map ..)
  rintro ((c | z) | z | e | ⟨e, y⟩) u h <;> simp only [shadow, ghost, truly, lawWith_call, under, flat, PMF.map_comp, lawWith_sample,
    lawWith_map, Core.right, via_call, lawWith_pure, PMF.pure_map]
  · rw [bh_eq, fixed_map, PMF.map_comp]; rfl
  · rw [ro_eq, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun y => by simp only [comp, put_inl])
  · rw [ro_eq, PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun y => by simp only [comp, put_inl])
  · have := fixed_output (asked := asked) g plain h e
    simp only [step, ask, Core.left, Core.right, via_call, lawWith_map, lawWith_seq, lawWith_call,
      under, flat, lawWith_sample, bh, System.bare, fixed_map, this, PMF.pure_map, PMF.pure_bind, Option.elim, lawWith_pure, ro_eq]
    simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map]
    exact congrArg (PMF.map · _) (funext fun y => congrArg (y, bare u.1.1, ·) (put_inl ..))
  · rfl
omit plain in
theorem read_set (set P : Cell S J → Option S.In) (s : (Keys S N asked).State) (z) :
    lawWith (logged (asked := asked) μ g) (patched asked set (call (.inr z))) (s, P) =
      (((set z).or (P z)).elim μ .pure).map fun y => (y, s, if set z = none then put P z y else P) := by
  rcases e : set z with _ | y <;>
    simp only [patched, via_call, e, Option.elim, lawWith_call, lawWith_pure, under, flat, lawWith_map, PMF.map_comp, ro_eq, Option.or,
      PMF.pure_map, if_true, reduceCtorEq, if_false]
  rfl
theorem until_won (p : Prog _ (Mid S N asked J) α) {φ : α → ℝ≥0∞} (one : ∀ a, φ a ≤ 1) {s} (h : Held k sk (bare s)) :
    let u : Ghost S N asked J × Prop × Prop := ((s, fun _ => none, []), False, False)
    mean (lawWith (shadow tag μ g k sk) p u) (fun r => φ r.1) ≤
      mean (lawWith (flagged tag μ g k sk) p ((fun _ => none, s, fun _ => none), False)) (fun r => φ r.1 + ind r.2.2) +
        mean (lawWith (shadow tag μ g k sk) p u) fun r => ind r.2.2.1 := by
  intro u
  refine (mean_mono _ (g' := fun r => ind (¬ r.2.2.1) * φ r.1 + ind r.2.2.1) fun r _ => ?_).trans ((mean_add ..).trans_le (add_le_add_left ?_ _))
  · by_cases d : r.2.2.1
    exacts [by rw [ind_pos d]; exact (one _).trans le_add_self, by simp [ind_pos d]]
  refine mean_lawWith_rel (Dead := (·.2.1)) (Bad := (·.2)) (Rel := fun u v => v.1.2.1 = u.1.1 ∧ (v.2 ↔ u.2.2) ∧ Held k sk (bare u.1.1) ∧
    (∀ z ∉ u.1.2.2.map (point tag g k sk), u.1.2.1 (.inl z) = (v.1.1 z).or (v.1.2.2 z)) ∧
    ∀ z ∈ u.1.2.2.map (point tag g k sk), u.1.2.1 (.inl z) ≠ none) ?_ ?_ ?_ (fun _ => mul_le_one' (ind_le_one _) (one _))
    (fun r d => by rw [ind_neg (not_not.2 d), zero_mul]) (fun r b => by rw [ind_pos b]; exact le_add_self)
    (fun _ _ _ _ => le_add_right (mul_le_of_le_one_left' (ind_le_one _))) p ⟨rfl, .rfl, h, fun _ _ => rfl, nofun⟩
  · intro c v b r m
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact .inl b
  · rintro ((c | z) | z | e | ⟨e, y⟩) u d r m
    case inr.tell => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact .inl d
    all_goals obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exacts [d, .inl d, .inl d, .inl d]
  rintro c ⟨⟨s, W, D⟩, d, w⟩ ⟨⟨set, s', P⟩, w'⟩ ⟨e, ew, h, off, full⟩
  obtain rfl : s = s' := e.symm
  simp only at h off full
  by_cases won : w' ∨ Hits g k sk s c
  · exact .of_forall _ fun r m _ => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact .inr (.inl won)
  have dead {c} {P' : PMF (Mid S N asked J c × ((Cell S J → Option S.In) × (Keys S N asked).State × (Cell S J → Option S.In)) × Prop)}
      {Rel : _ → _ → Prop} (a : ∀ r ∈ (shadow tag μ g k sk c ((s, W, D), d, w)).support, r.2.2.1) :
      Coupled (fun r r' => r.2.2.1 ∨ Rel r r') 1 0 (shadow tag μ g k sk c ((s, W, D), d, w)) P' := fun F F' _ le => by
    rw [one_mul, add_zero]
    exact mean_le _ fun r m => le_mean _ fun r' _ => le r r' (.inl (a r m))
  have hash z (q : z ∉ D.map (point tag g k sk)) y : (∀ z' ∉ D.map (point tag g k sk), put W (.inl z) y (.inl z') =
      (set z').or ((if set z = none then put P z y else P) z')) ∨ y ∉ (((set z).or (P z)).elim μ .pure).support := by
    by_contra! n
    obtain ⟨⟨z', m, n⟩, hy⟩ := n
    by_cases e : z' = z
    · subst e
      rcases a : set z' with _ | v
      · simp [a] at n
      · rw [a] at hy
        obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
        exact n (by rw [put_self, a]; rfl)
    · rw [put_ne (by simpa using e), off z' m] at n
      split_ifs at n
      exacts [n (by rw [put_ne e]), n rfl]
  have ew : w' ↔ w := ew
  rcases c with (c | z) | z | e | ⟨e, y⟩ <;> simp only [Hits, or_false] at won
  · simp only [shadow, ghost, flagged, under, feigned, patched, via_call, lawWith_map, lawWith_call, flat, lawWith_sample, PMF.map_comp]
    exact coupled_both _ fun r m => .inr (.inr ⟨rfl, rfl, by simpa [Hits] using ew, fixed_leaves g (held_host h c) r m, off, full⟩)
  · by_cases q : z ∈ D.map (point tag g k sk)
    · exact dead fun r m => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact .inr ⟨q, mt ew.2 won⟩
    simp only [shadow, ghost, flagged, under, feigned, lawWith_map, PMF.map_comp, show W (.inl z) = _ from off z q]
    erw [read_set, PMF.map_comp]
    exact coupled_both _ fun y m => .inr (.inr ⟨rfl, rfl, by simpa [Hits] using ew, h, (hash z q y).resolve_right (not_not.2 m),
      fun z' m => put_keeps (full z' m) _ _⟩)
  · by_cases q : z ∈ D.map (point tag g k sk)
    · exact dead fun r m => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact .inr ⟨q, mt (or_congr_left ew).2 won⟩
    simp only [shadow, ghost, flagged, under, feigned, lawWith_map, Core.right, via_call, PMF.map_comp, show W (.inl z) = _ from off z q]
    erw [read_set, PMF.map_comp]
    exact coupled_both _ fun y m => .inr (.inr ⟨rfl, rfl, or_congr_left ew, h, (hash z q y).resolve_right (not_not.2 m),
      fun z' m => put_keeps (full z' m) _ _⟩)
  · by_cases q : W (.inl (point tag g k sk e)) = none
    swap; · exact dead fun r m => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact .inr ⟨q, mt ew.2 won⟩
    simp only [shadow, ghost, flagged, under, feigned, lawWith_map, lawWith_sample, PMF.map_comp, q, Option.elim]
    refine coupled_both _ fun y m => .inr (.inr ⟨rfl, rfl, by simpa [Hits] using ew, h, fun z m => ?_,
      List.forall_mem_cons.2 ⟨by simp, fun z' m => put_keeps (full z' m) _ _⟩⟩)
    simp only [comp, List.map_cons, List.mem_cons, not_or] at m
    exact (put_ne (by simpa using m.1)).trans (off z m.2)
  · by_cases q : W (.inl (point tag g k sk e)) = some y
    swap; · exact dead fun r m => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact .inr ⟨q, mt ew.2 won⟩
    have := fixed_output (asked := asked) g plain h e
    simp only [shadow, flagged, under, feigned, ask, Core.left, Core.right, via_call, lawWith_map, lawWith_call, flat, lawWith_sample,
      System.host, fixed_map, show s.1 = (bare s).1 from rfl, show s.2.1 = (bare s).2 from rfl, this, PMF.pure_map]
    refine .pure (.inr (.inr ⟨trivial, rfl, by simpa [Hits] using ew, h, fun z m => ?_, fun z m => full z ((List.filter_sublist.map _).subset m)⟩))
    by_cases a : z = point tag g k sk e
    · subst a; exact q.trans (by simp [point])
    · refine (off z fun b => m ?_).trans (congrArg (Option.or · _) (up_ne a).symm)
      obtain ⟨e', m', rfl⟩ := List.mem_map.1 b
      exact List.mem_map_of_mem (List.mem_filter.2 ⟨m', by simpa using a⟩)
omit plain in
theorem shadow_birthday {γ : ℝ≥0∞} (hγ : ∀ y, μ y ≤ γ) {p : Prog _ (Mid S N asked J) α} {q : ℕ}
    (hp : Law.Calls (fun | .inl (.inl _) => false | _ => true) p q) (s) :
    mean (lawWith (shadow tag μ g k sk) p ((s, fun _ => none, []), False, False)) (fun r => ind (¬ OneToOne r.2.1.2.1)) ≤ q.choose 2 * γ := by
  refine birthday_of hγ (fun u : Ghost S N asked J × Prop × Prop => u.1.2.1) ?_ hp rfl
  rintro ((c | z) | z | e | ⟨e, y⟩) u <;> simp only [shadow, ghost, PMF.map_comp]
  · exact .inl fun r m => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rfl
  iterate 3 exact (hash_step μ _ _ _ (fun r : _ × Ghost S N asked J × Prop × Prop => r.2.1.2.1) fun _ => rfl).imp_right fun e => ⟨trivial, _, _, e, fun _ => rfl⟩
  exact .inl fun r m => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; rfl
end Vrf.Transparency.Cascade
