import Vrf.Hash.Clock.Proof.Values
import Vrf.Hash.Proof.Paths
/-! The owner's algorithms under a fixed hash, in terms of its values. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Function Shape
variable {s : Shape} {Msg α β : Type} {g : Point s Msg → Node} {y : Name s → Node}

theorem each_id {n : ℕ} (f : Fin n → α) : each (M := Id) n f = f := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih => show Fin.cons (f 0) (each (M := Id) n fun i => f i.succ) = f; rw [ih]; exact Fin.cons_self_tail f
theorem mapM_id (f : α → β) (l : List α) : l.mapM (m := Id) f = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ih]; rfl
/-- The least counter of a row of digests that fits, with its digits. -/
def pick (row : Fin s.tries → Node) : Option (Fin s.tries × s.c.Digits) :=
  first (M := Id) (fun c => Option.map (c, ·) (if s.c.Fits (s.c.read (row c)) then some (s.c.read (row c)) else none)) (List.finRange _)
theorem first_id (f : α → Option β) (l : List α) : first (M := Id) f l = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons a l ih => show (f a).elim (first (M := Id) f l) some = _; rw [List.findSome?_cons, ih]; cases f a <;> rfl
theorem pick_some {row : Fin s.tries → Node} {d} (h : pick row = some d) : s.c.Fits d.2 ∧ d.2 = s.c.read (row d.1) := by
  rw [pick, first_id] at h
  obtain ⟨c, -, e⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at e with f
  · cases e; exact ⟨f, rfl⟩
  · cases e
theorem pick_none {row : Fin s.tries → Node} : pick row = none ↔ ∀ c, ¬ s.c.Fits (s.c.read (row c)) := by
  rw [pick, first_id]; simp
theorem least_id (k r t m) : least (M := Id) g k r t m = pick fun c => g (.digest k r (.ofNat _ t) m c) := rfl
theorem spend_cons (u : State s) (m e l) : spend (M := Id) g u m (e :: l) = (least (M := Id) g e.1 e.2.2 u.now m).elim
    (spend (M := Id) g u m l) fun d => (some ⟨e.2.2, d.1, .ofNat _ e.1, values (M := Id) g e d.2,
      siblings (M := Id) (par (M := Id) g) (fun k => u.leaves (.ofNat _ k)) s.g e.1⟩, l) := by rw [spend]; rfl
theorem digits_id (k r t m c) : digits (M := Id) g k r t m c =
    if s.c.Fits (s.c.read (g (.digest k r (.ofNat _ t) m c))) then some (s.c.read (g (.digest k r (.ofNat _ t) m c))) else none := rfl
theorem root_id (t m) (σ : Sig s) : root (M := Id) g t m σ = if σ.path.length ≠ s.g then none else
    (digits (M := Id) g (σ.key t) σ.clock t m σ.ctr).elim none fun d => some (climb (M := Id) (par (M := Id) g) 0 (σ.key t)
      (cut 16 (g (.leaf (σ.key t) (fun i => steps (M := Id) g (σ.key t) i (d i) (s.c.top - d i) (σ.vals i))
        (ticks (M := Id) g (σ.key t) (t % s.w) (s.w - 1 - t % s.w) σ.clock)))) σ.path) := by
  rw [root]; split_ifs; · rfl
  simp only [each_id]; rfl

variable (y)
def ent (j : ℕ) (k : s.Key) : Entry s := (k, y (.ks k), ck y k j)
def lv (k : s.Key) : Half := cut 16 (y (.leaf k))
def roots : s.Roots := fun c => tv y (2 ^ (s.h - s.g) + c)
def path (k : s.Key) : List Half := (List.range s.g).map fun l => tv y (2 ^ (s.h - l) + ((k / 2 ^ l) ^^^ 1))
/-- The owner's state in slot now, with the keys rest of the run unspent. -/
def conc (now : ℕ) (rest : List (Fin s.m)) : State s :=
  ⟨now, sd y (min (now / s.w + 1) s.R), rest.map fun o => ent y (now % s.w) (s.key (now / s.w) o), lv y⟩
def sig (k : s.Key) (j : ℕ) (d : Fin s.tries × s.c.Digits) : Sig s := ⟨ck y k j, d.1, .ofNat _ k, fun i => ch y k i (d.2 i), path y k⟩
variable (s) in
def later (now : ℕ) (rest : List (Fin s.m)) : List (Fin s.m) :=
  if s.N ≤ now + 1 then [] else if (now + 1) % s.w = 0 then List.finRange _ else rest
/-- The key that signs, the keys left and the keys tried. -/
def choose (row : Fin s.m → Fin s.tries → Node) :
    List (Fin s.m) → Option (Fin s.m × Fin s.tries × s.c.Digits) × List (Fin s.m) × List (Fin s.m)
  | [] => (none, [], [])
  | o :: l => (pick (row o)).elim ((choose row l).1, (choose row l).2.1, o :: (choose row l).2.2) fun d => (some (o, d), l, [o])
variable {y}

namespace Holds
variable (h : Holds g y)
include h
theorem steps (k i) {a n : ℕ} (l : a + n ≤ s.c.top) : steps (M := Id) g k i a n (ch y k i a) = ch y k i (a + n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    show Clock.steps (M := Id) g k i (a + 1) n (cut 16 (g _)) = _
    rw [h.step k i (by omega), ih (by omega)]; congr 1; omega
theorem ticks (k) {a n : ℕ} (l : a + n < s.w) : ticks (M := Id) g k a n (ck y k a) = ck y k (a + n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    show Clock.ticks (M := Id) g k (a + 1) n (cut 16 (g _)) = _
    rw [h.tick k (by omega), ih (by omega)]; congr 1; omega
theorem values (k r) (d : s.c.Digits) : values (M := Id) g (k, y (.ks k), r) d = fun i => ch y k i (d i) := by
  rw [Clock.values, each_id]; funext i
  show Clock.steps (M := Id) g k i 0 (d i) (cut 16 (g _)) = _
  rw [h.start, h.steps k i (by have := s.c.le_top (d i); omega), zero_add]
theorem entry {k : ℕ} (l : k < s.R) (o) : entry (M := Id) g (sd y k) k o = ent y 0 (s.key k o) := by
  show (s.key k o, g _, cut 16 (g _)) = _
  rw [h.seed l, h.clock l]; rfl
theorem leafOf (k) : leafOf (M := Id) g (ent y 0 k) = lv y k := by
  show cut 16 (g (.leaf k (Clock.values (M := Id) g (k, y (.ks k), _) _) (Clock.ticks (M := Id) g k 0 _ (ck y k 0)))) = _
  rw [h.values, h.ticks k (by have := s.hw.1; omega), zero_add, s.c.top_val]; exact congrArg (cut 16 ·) (h.leaf k)
theorem seeds {k : ℕ} (l : k ≤ s.R) : walk (M := Id) (fun _ x => g (.next x)) k (sd y 0) = sd y k := by
  refine (walkI_const (fun x => g (.next x)) k _).trans ?_
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih (by omega), h.next l]
theorem nodeI {l i : ℕ} (hl : l ≤ s.h) (hi : i < 2 ^ (s.h - l)) :
    nodeI (par (M := Id) g) (fun k => lv y (.ofNat _ k)) l i = tv y (2 ^ (s.h - l) + i) := by
  induction l generalizing i with
  | zero =>
    rw [nodeI_zero, tv, place, if_neg (by simp), lv]; congr 3
    exact Fin.ext (by simp)
  | succ l ih =>
    have e : 2 ^ (s.h - l) = 2 * 2 ^ (s.h - (l + 1)) := by rw [← pow_succ']; congr 1; omega
    have b : 2 ^ (s.h - l) ≤ 2 ^ s.h := Nat.pow_le_pow_right two_pos (Nat.sub_le ..)
    rw [nodeI_succ, ih (by omega) (by omega), ih (by omega) (by omega), ← h.node (a := 2 ^ (s.h - (l + 1)) + i) (by positivity) (by omega), e]
    show cut 16 (g _) = _
    rw [show s.h - 1 - l = s.h - (l + 1) by omega, mul_add, add_assoc]
theorem siblings (k : s.Key) : siblings (M := Id) (par (M := Id) g) (fun k => lv y (.ofNat _ k)) s.g k = path y k := by
  refine (siblingsI_eq ..).trans (List.map_congr_left fun l hl => ?_)
  have hl : l < s.h := (List.mem_range.1 hl).trans_le s.hg.1
  refine h.nodeI hl.le (Nat.xor_lt_two_pow (Nat.div_lt_of_lt_mul ?_) (Nat.one_lt_two_pow (by omega)))
  rw [← pow_add, Nat.add_sub_cancel' hl.le]; exact k.2
omit h in
theorem tree_lt (k : s.Key) : (k : ℕ) / 2 ^ s.g < 2 ^ (s.h - s.g) :=
  Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' s.hg.1]; exact k.2)
theorem climb (k : s.Key) : climb (M := Id) (par (M := Id) g) 0 k (lv y k) (path y k) = roots y (s.tree k) := by
  have e := climbI_node (par (M := Id) g) (fun k => lv y (.ofNat _ k)) s.g 0 k
  rw [zero_add, h.nodeI s.hg.1 (tree_lt k), nodeI_zero] at e
  simp only [zero_add, ← siblingsI_eq, Fin.ofNat_val_eq_self] at e
  rw [← h.siblings, roots, Shape.tree, ofNat_val (tree_lt k)]; exact e
theorem enter {k : ℕ} (l : k < s.R) : enter (M := Id) g (sd y k) k (lv y) = conc y (k * s.w) (List.finRange _) := by
  show State.mk _ (g _) (List.mapM (m := Id) _ _) _ = _
  rw [mapM_id, h.next l, conc, Nat.mul_div_cancel _ s.hw.1, Nat.mul_mod_left, min_eq_left l]
  congr 2; funext o; exact h.entry l o
theorem keygen : keygen (M := Id) g (sd y 0) = (roots y, conc y 0 (List.finRange _)) := by
  have e : (each (M := Id) _ fun k : s.Key => Clock.leafOf (M := Id) g (Clock.entry (M := Id) g
      (walk (M := Id) (fun _ x => g (.next x)) (k / s.m) (sd y 0)) (k / s.m) (.ofNat _ k))) = lv y := by
    rw [each_id]; funext k; rw [h.seeds (run_lt k).le, h.entry (run_lt k), key_self, h.leafOf]
  have f : ∀ v, v = lv y → ((each (M := Id) _ fun c => Hash.node (M := Id) (par (M := Id) g) (fun k => v (.ofNat _ k)) s.g c : s.Roots),
      Clock.enter (M := Id) g (sd y 0) 0 v) = (roots y, conc y 0 (List.finRange _)) := by
    rintro _ rfl
    rw [each_id, h.enter s.R_pos, zero_mul]; congr 1; funext c; exact h.nodeI s.hg.1 c.2
  exact f _ e
theorem tick' {now : ℕ} (l : now < s.N) (rest) : Clock.tick (M := Id) g (conc y now rest) = conc y (now + 1) (later s now rest) := by
  have w := s.hw.1
  have r := slot_run l
  unfold Clock.tick later
  rw [show (conc y now rest).now = now from rfl]
  split_ifs with a b
  · have : s.R - 1 ≤ now / s.w := (Nat.le_div_iff_mul_le w).2 (by
      rw [Nat.sub_mul]; unfold Shape.N at a; unfold Shape.R; omega)
    have := Nat.div_le_div_right (c := s.w) (show now ≤ now + 1 by omega)
    show State.mk _ _ _ _ = State.mk _ _ _ _
    simp only [conc]; congr 2; omega
  · have e : (now + 1) / s.w = now / s.w + 1 := Nat.succ_div_of_mod_eq_zero b
    have l' : (now + 1) / s.w < s.R := slot_run (not_le.1 a)
    show Clock.enter (M := Id) g (sd y _) ((now + 1) / s.w) (lv y) = _
    rw [min_eq_left r, ← e, h.enter l', Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero b)]
  · have e : (now + 1) / s.w = now / s.w := Nat.succ_div_of_mod_ne_zero b
    have e' : (now + 1) % s.w = now % s.w + 1 := by
      have := Nat.div_add_mod (now + 1) s.w; have := Nat.div_add_mod now s.w; rw [e] at *; omega
    show State.mk _ _ (List.mapM (m := Id) _ _) _ = _
    rw [mapM_id]; simp only [conc, e, e', List.map_map]; congr 2; funext o
    exact congrArg (fun r => (_, _, r)) (h.ticks _ (e' ▸ Nat.mod_lt _ w))
theorem spend {now : ℕ} (l : now < s.N) (rest m) (keys : List (Fin s.m)) :
    let c := choose (fun o c => g (.digest (s.key (now / s.w) o) (ck y (s.key (now / s.w) o) (now % s.w)) (.ofNat _ now) m c)) keys
    spend (M := Id) g (conc y now rest) m (keys.map fun o => ent y (now % s.w) (s.key (now / s.w) o)) =
      (c.1.map fun r => sig y (s.key (now / s.w) r.1) (now % s.w) r.2, c.2.1.map fun o => ent y (now % s.w) (s.key (now / s.w) o)) := by
  induction keys with
  | nil => rfl
  | cons o keys ih =>
    rw [List.map_cons, spend_cons, least_id, ih]
    simp only [choose, ent, conc, h.values, h.siblings]
    cases pick _ <;> rfl
/-- A signature made of the owner's values is accepted. -/
theorem root {t : ℕ} {m : Msg} {σ : Sig s} (d : s.c.Digits) (f : s.c.Fits d) (c : σ.clock = ck y (σ.key t) (t % s.w))
    (e : d = s.c.read (g (.digest (σ.key t) σ.clock (.ofNat _ t) m σ.ctr))) (v : ∀ i, σ.vals i = ch y (σ.key t) i (d i))
    (p : σ.path = path y (σ.key t)) : root (M := Id) g t m σ = some (roots y (s.tree (σ.key t))) := by
  have w := Nat.mod_lt t s.hw.1
  rw [root_id, if_neg (by simp [p, path]), digits_id, ← e, if_pos f, Option.elim_some]
  have : (fun i => Clock.steps (M := Id) g (σ.key t) i (d i) (s.c.top - d i) (σ.vals i)) = fun i => ch y (σ.key t) i s.c.top := by
    funext i; have := s.c.le_top (d i); rw [v, h.steps _ _ (by omega)]; congr 1; omega
  rw [this, c, h.ticks _ (by omega), show t % s.w + (s.w - 1 - t % s.w) = s.w - 1 by omega, h.leaf, p]
  exact congrArg some (h.climb _)
end Holds
end Vrf.Hash.Clock
