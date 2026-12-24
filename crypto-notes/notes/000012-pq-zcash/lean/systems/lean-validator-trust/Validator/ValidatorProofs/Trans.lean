import Validator.ValidatorProofs.Sim
import Validator.ValidatorProofs.Unif
import Validator.ValidatorProofs.Wires
/-! The interpreter on bytes: digest paths, columns and back-chains of calls, their uniqueness and their stability under a larger graph (so they survive every new point), the wires built from them, and the correctness of column openings read from the log. -/
open Finset PolyMultLevels PolyMultLevels.Iop TapeTheorems
open scoped Classical NNReal
set_option linter.deprecated false
namespace ByteValidator.SealLevels
abbrev Lab := Wd 32
theorem fit_len (n s) : (fit n s).length = n := by simp [fit, zero]
theorem fit_eq {n} {s : Str} (h : s.length ≤ n) : fit n s = s ++ zero (n - s.length) := by
  simp [fit, zero, List.take_append, List.take_of_length_le h]
theorem fit_self {n} {s : Str} (h : s.length = n) : fit n s = s := by simp [fit_eq h.le, h, zero]
theorem fit_take {n m} {s t : Str} (h : s.length = m) (l : m ≤ n) : (fit n (s ++ t)).take m = s := by
  rw [fit, List.take_take, min_eq_left l, List.append_assoc, List.take_left' h]
def w32 (s : Str) : Lab := ⟨fit 32 s, fit_len _ _⟩
/-- The kind of a call; the 32 bytes at o. -/
def kd (p : Pt) : ℕ := (p[5]!).1 % 16
def At (p : Pt) (o : ℕ) (k : Lab) : Prop := k.1 = (p.drop o).take 32
def flds (p : Pt) : List Lab := [w32 (p.drop 8), w32 (p.drop 40), w32 (p.drop 72)]
theorem At.eq {p o k} (h : At p o k) : k = w32 (p.drop o) := Subtype.ext (h.trans (by
  have := k.2; rw [h, List.length_take] at this
  exact (List.take_append_of_le_length (by omega)).symm))
section
variable {k h j b ix : ℕ} {C D : Str}
theorem gp_kd : kd (gp k h j b ix C D) = k % 16 := by simp [kd, gp, le, Fin.ofNat]
theorem gp_8 : (gp k h j b ix C D).drop 8 = fit 32 C ++ fit 88 D := by simp [gp, le]
theorem gp_40 : (gp k h j b ix C D).drop 40 = fit 88 D := by
  rw [show 40 = 8 + 32 from rfl, ← List.drop_drop, gp_8, List.drop_left' (fit_len _ _)]
theorem gp_C (c : Lab) : At (gp k h j b ix c.1 D) 8 c := by rw [At, gp_8, List.take_left' (fit_len _ _), fit_self c.2]
end
variable (g : Pt → Lab → Prop)
/-- Open d, read the next digest at the next offset, and so on down to s. A column of m blocks, below the offsets dn. -/
def Pth : List ℕ → Str → Pt → Prop
  | [], d, s => ∃ k : Lab, k.1 = d ∧ g s k
  | o :: os, d, s => ∃ s', (∃ k : Lab, k.1 = d ∧ g s' k) ∧ Pth os ((s'.drop o).take 32) s
def Col (dn : List ℕ) (m : ℕ) (d c : Str) : Prop :=
  ∃ p : ℕ → Pt, (∀ j < m, Pth g (dn ++ .replicate (m - 1 - j) 8) d (p j)) ∧ c = (List.range m).flatMap fun j => (p j).drop 40
def dirs (n x : ℕ) : List ℕ := ((List.range n).reverse.map fun i => x / 2 ^ i % 2).map (40 + 32 * ·)
/-- sid is the digest of the list x, by calls that hold digests at bytes 8, 40, 72 only. -/
structure Sid (Sh : Type) where
  Ev : (Pt → Lab → Prop) → Sh → Lab → Prop
  kind : ∀ {g x k}, Ev g x k → ∃ p, g p k ∧ kd p = 0
  inj : ∀ {g x x' k}, Bij g → Ev g x k → Ev g x' k → x = x'
  reach : ∀ {g g'} {t : Lab → Prop}, (∀ w k, g w k → t k → g' w k ∧ ∀ k' ∈ flds w, t k') → ∀ {x k}, t k → Ev g x k → Ev g' x k
variable {Sh : Type} (S : Sid Sh)
inductive Back : Lab → Option Lab → List Lab → Option Sh × Str → Prop
  | sid {x k} : S.Ev g x k → Back k none [] (some x, [])
  | rnd {p k} : g p k → kd p = 2 → Back k (some k) [] (none, [])
  | abs {p k k' l rs s} : g p k → kd p = 1 → At p 8 k' → Back k' l rs s → Back k l rs (s.1, s.2 ++ (p.drop 40).take 64)
  | root {p k k' rt l rs s} : g p k → kd p = 9 → At p 8 k' → At p 40 rt → Back k' l rs s → Back k l (rt :: rs) s
inductive Says (p : Pt) : Option Lab → Lab → Option Sh × Str → Prop
  | mk {k l rs s} : At p 8 k → Back g S k l rs s → Says p l (rs.headD k) (s.1, s.2 ++ (p.drop 40).take 48)
variable {g S}
theorem Back.uniq (b : Bij g) {k l rs s} (h : Back g S k l rs s) : ∀ {l' rs' s'}, Back g S k l' rs' s' → l = l' ∧ rs = rs' ∧ s = s' := by
  have no : ∀ {p p' k}, g p k → g p' k → kd p = kd p' := fun x y => b.2 _ _ _ x y ▸ rfl
  induction h with
  | sid e =>
    obtain ⟨_, u, v⟩ := S.kind e
    rintro _ _ _ (e' | ⟨x, y⟩ | ⟨x, y, -⟩ | ⟨x, y, -⟩)
    · exact ⟨rfl, rfl, S.inj b e e' ▸ rfl⟩
    all_goals have := no u x; omega
  | rnd u v =>
    rintro _ _ _ (e | ⟨x, y⟩ | ⟨x, y, -⟩ | ⟨x, y, -⟩)
    · obtain ⟨_, x, y⟩ := S.kind e; have := no u x; omega
    · exact ⟨rfl, rfl, rfl⟩
    all_goals have := no u x; omega
  | abs u v a _ ih =>
    rintro _ _ _ (e | ⟨x, y⟩ | ⟨x, y, a', z⟩ | ⟨x, y, -⟩)
    · obtain ⟨_, x, y⟩ := S.kind e; have := no u x; omega
    · have := no u x; omega
    · cases b.2 _ _ _ u x; cases a.eq.trans a'.eq.symm
      obtain ⟨rfl, rfl, rfl⟩ := ih z; exact ⟨rfl, rfl, rfl⟩
    · have := no u x; omega
  | root u v a r _ ih =>
    rintro _ _ _ (e | ⟨x, y⟩ | ⟨x, y, -⟩ | ⟨x, y, a', r', z⟩)
    · obtain ⟨_, x, y⟩ := S.kind e; have := no u x; omega
    · have := no u x; omega
    · have := no u x; omega
    · cases b.2 _ _ _ u x; cases a.eq.trans a'.eq.symm; cases r.eq.trans r'.eq.symm
      obtain ⟨rfl, rfl, rfl⟩ := ih z; exact ⟨rfl, rfl, rfl⟩
theorem Pth.lab : ∀ {os d s}, Pth g os d s → ∃ k : Lab, k.1 = d
  | [], _, _, ⟨k, e, _⟩ => ⟨k, e⟩
  | _ :: _, _, _, ⟨_, ⟨k, e, _⟩, _⟩ => ⟨k, e⟩
theorem Pth.uniq (b : Bij g) : ∀ {os d s s'}, Pth g os d s → Pth g os d s' → s = s'
  | [], _, _, _, ⟨_, e, x⟩, ⟨_, e', y⟩ => b.2 _ _ _ x (Subtype.ext (e'.trans e.symm) ▸ y)
  | _ :: _, _, _, _, ⟨_, ⟨_, e, x⟩, u⟩, ⟨_, ⟨_, e', y⟩, v⟩ => by
    cases b.2 _ _ _ x (Subtype.ext (e'.trans e.symm) ▸ y); exact u.uniq b v
theorem Col.uniq (b : Bij g) {dn m d c c'} : Col g dn m d c → Col g dn m d c' → c = c' := by
  rintro ⟨p, x, rfl⟩ ⟨p', y, rfl⟩
  exact List.flatMap_congr fun j h => by rw [(x j (List.mem_range.1 h)).uniq b (y j (List.mem_range.1 h))]
section
variable {g' : Pt → Lab → Prop} {t : Lab → Prop} (c : ∀ w k, g w k → t k → g' w k ∧ ∀ k' ∈ flds w, t k')
include c
theorem Back.reach {k l rs s} (h : Back g S k l rs s) : t k → Back g' S k l rs s ∧ (∀ x ∈ rs, t x) ∧ ∀ x ∈ l, t x := by
  induction h with
  | sid e => exact fun u => ⟨.sid (S.reach c u e), nofun, nofun⟩
  | rnd x y => exact fun u => ⟨.rnd (c _ _ x u).1 y, nofun, by rintro _ ⟨⟩; exact u⟩
  | abs x y a _ ih => exact fun u => (ih (a.eq ▸ (c _ _ x u).2 _ (.head _))).imp_left (.abs (c _ _ x u).1 y a)
  | root x y a r _ ih =>
    exact fun u => (ih (a.eq ▸ (c _ _ x u).2 _ (.head _))).imp (.root (c _ _ x u).1 y a r)
      (.imp_left fun z => List.forall_mem_cons.2 ⟨r.eq ▸ (c _ _ x u).2 _ (.tail _ (.head _)), z⟩)
theorem Pth.reach : ∀ {os s} {k : Lab}, (∀ o ∈ os, o = 8 ∨ o = 40 ∨ o = 72) → t k → Pth g os k.1 s → Pth g' os k.1 s
  | [], _, _, _, u, ⟨k, e, x⟩ => ⟨k, e, (c _ _ x (Subtype.ext e ▸ u)).1⟩
  | o :: os, _, _, h, u, ⟨s', ⟨k, e, x⟩, y⟩ => by
    have v := c _ _ x (Subtype.ext e ▸ u)
    obtain ⟨k', e'⟩ := y.lab
    refine ⟨s', ⟨k, e, v.1⟩, e' ▸ Pth.reach (fun o m => h o (.tail _ m)) (At.eq e' ▸ v.2 _ ?_) (e' ▸ y)⟩
    rcases h o (.head _) with rfl | rfl | rfl <;> simp [flds]
theorem Col.reach {n x m s} {k : Lab} (u : t k) : Col g (dirs n x) m k.1 s → Col g' (dirs n x) m k.1 s :=
  .imp fun _ => .imp_left fun h j l => (h j l).reach c (fun o m => by
    simp only [dirs, List.mem_append, List.mem_map, List.mem_replicate] at m
    rcases m with ⟨_, ⟨i, -, rfl⟩, rfl⟩ | m <;> omega) u
end
def labW (a : Ans) : Lab := ⟨lab a, by simp [lab, (a 0).2]⟩
variable (S) in
noncomputable def wires : Wires Ans (ℕ × ℕ × ℕ) (Option Str) (Option Sh × Str) where
  W := Pt
  Lab := Lab
  ν := .uniform _
  lab := labW
  unif k := by
    rw [P_unif, wd_card]
    exact (Pr_mono fun a e => congrArg Subtype.val e).trans ((lab_law k.1).trans_eq (by norm_num))
  flds := flds
  three _ := le_rfl
  Opens g k q c := ∃ s, c = some s ∧ Col g (dirs q.1 q.2.2) q.2.1 k.1 s
  Says g := Says g S
  reachO _ _ _ c _ _ _ u := fun ⟨s, e, h⟩ => ⟨s, e, h.reach c u⟩
  reachS g g' t c w p k s u h := by
    obtain ⟨a, h⟩ := h
    have v := a.eq ▸ u _ (.head _)
    obtain ⟨x, y, z⟩ := h.reach c v
    refine ⟨.mk a x, ?_, z⟩
    rename_i rs _
    cases rs; exacts [v, y _ (.head _)]
  uniqO _ _ _ _ _ b := by rintro ⟨_, rfl, h⟩ ⟨_, rfl, h'⟩; rw [h.uniq b h']
  uniqS g w p k s p' k' s' b := by
    rintro ⟨a, h⟩ ⟨a', h'⟩
    cases a.eq.trans a'.eq.symm
    obtain ⟨rfl, rfl, rfl⟩ := h.uniq b h'
    exact ⟨rfl, rfl, rfl⟩
/-- The graph of digests of a log. -/
def gr (G : Log) (p : Pt) (k : Lab) : Prop := ∃ a, G p = some a ∧ labW a = k
theorem gr_iff {G p k} : gr G p k ↔ dig G p = some k.1 := by simp [gr, dig, labW, Subtype.ext_iff]
theorem gr_of {G p s} (h : dig G p = some s) : ∃ k : Lab, k.1 = s ∧ gr G p k := by
  obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨labW a, rfl, a, e, rfl⟩

section openings
variable {G : Log} {sid : Str} {l : ℕ}
theorem Col.up {dn m d c p o} {k : Lab} (z : g p k) (a : ∀ k' : Lab, k'.1 = d → At p o k') : Col g dn m d c → Col g (o :: dn) m k.1 c :=
  .imp fun _ => .imp_left fun h j l => ⟨p, ⟨k, rfl, z⟩, by obtain ⟨k', e⟩ := (h j l).lab; rw [← a k' e, e]; exact h j l⟩
theorem colDig_ok {q} : ∀ n {f h c h' i c0}, colDig G l q n f h c = some h' → c.length = 88 * n → Col (gr G) [] i h c0 →
    Col (gr G) [] (i + n) h' (c0 ++ c)
  | 0, _, _, _, _, _, _, e, t, o => by cases e; rwa [List.length_eq_zero_iff.1 t, List.append_nil]
  | n + 1, f, h, c, _, i, c0, e, t, o => by
    obtain ⟨_, x, y⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨k', rfl, z⟩ := gr_of x
    obtain ⟨p, u, rfl⟩ := o.up z fun k e => e ▸ gp_C k
    have := colDig_ok n (i := i + 1) y (by simp; omega) ⟨fun j => if j < i then p j else gp (4 + 16 * l) n f 0 q h (c.take 88), fun j l => by
      dsimp only
      split_ifs with a
      · have := u j a
        rwa [List.nil_append, show i + 1 - 1 - j = i - 1 - j + 1 by omega, List.replicate_succ]
      · rw [show i + 1 - 1 - j = 0 by omega]; exact ⟨k', rfl, z⟩, rfl⟩
    dsimp only at this
    rwa [List.range_succ, List.flatMap_append, List.flatMap_congr (g := fun j => (p j).drop 40) fun j m => by rw [if_pos (List.mem_range.1 m)],
      List.flatMap_singleton, if_neg (lt_irrefl _), gp_40, fit_self (by simp; omega), List.append_assoc, List.take_append_drop,
      Nat.add_right_comm] at this
theorem readCols_ok {nb} : ∀ qs {s r}, readCols G sid l nb qs s = some r → ∀ z ∈ r.1, Col (gr G) [] ((nb + 87) / 88) z.2.2 z.2.1
  | [], _, _, e => by cases e; nofun
  | q :: qs, s, r, e => by
    rw [readCols] at e; split_ifs at e
    obtain ⟨h, x, y⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨r', y2, rfl⟩ := Option.map_eq_some_iff.1 y
    exact List.forall_mem_cons.2 ⟨by simpa using colDig_ok (i := 0) _ x (fit_len _ _) ⟨fun _ => [], nofun, rfl⟩, readCols_ok qs y2⟩
variable {ht m : ℕ}
local notation "Op" ht:max q:max h:max c:max => Col (gr G) (dirs ht q) m h c
theorem node_ok {x a b z q c} (e : node G sid l (ht + 1) x a b = some z) : Op ht q (if q / 2 ^ ht % 2 = 0 then a else b) c → Op (ht + 1) q z c := by
  obtain ⟨k', rfl, z⟩ := gr_of e
  rw [show dirs (ht + 1) q = (40 + 32 * (q / 2 ^ ht % 2)) :: dirs ht q by simp [dirs, List.range_succ]]
  refine Col.up z fun k u => ?_
  rw [At, ← List.drop_drop, gp_40]
  split_ifs at u with p1
  · rw [p1, List.drop_zero, fit_take (fit_len _ _) (by decide), ← u, fit_self k.2]
  · rw [show q / 2 ^ ht % 2 = 1 by omega, fit_eq (by simp [fit_len]), List.append_assoc, List.drop_left' (fit_len _ _),
      List.take_left' (fit_len _ _), ← u, fit_self k.2]
theorem alone_ok {wd x h s z q c} (e : alone G sid l (ht + 1) wd x h s = some z) (t : q / 2 ^ ht = x) (o : Op ht q h c) : Op (ht + 1) q z.1 c := by
  rw [alone] at e
  generalize (if x ^^^ 1 < wd then s.take 32 else zero 32) = sib at e
  generalize (if x ^^^ 1 < wd then s.drop 32 else s) = s' at e
  split_ifs at e with _ p <;> obtain ⟨_, e2, rfl⟩ := Option.map_eq_some_iff.1 e <;> exact node_ok e2 (by simpa [t, p])
theorem climb1_ok {wd} : ∀ d {s r}, climb1 G sid l (ht + 1) wd d s = some r → ∀ z ∈ d, ∃ h', (z.1 / 2, h') ∈ r.1 ∧
    ∀ q c, q / 2 ^ ht = z.1 → Op ht q z.2 c → Op (ht + 1) q h' c
  | [], _, _, _ => nofun
  | [(x, h)], _, _, e => by
    obtain ⟨z, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    exact List.forall_mem_singleton.2 ⟨_, .head _, fun _ _ => alone_ok e2⟩
  | (x, h) :: (y, h') :: d, s, r, e => by
    rw [climb1] at e
    split_ifs at e with p <;> obtain ⟨z, u, e⟩ := Option.bind_eq_some_iff.1 e <;> obtain ⟨r', e2, rfl⟩ := Option.map_eq_some_iff.1 e
    · obtain ⟨p, rfl⟩ := p
      exact List.forall_mem_cons.2 ⟨⟨_, .head _, fun q c t o => node_ok u (by simpa [t, p])⟩, List.forall_mem_cons.2
        ⟨⟨z, by rw [show (x + 1) / 2 = x / 2 by omega]; exact .head _, fun q c t o => node_ok u (by rwa [if_neg (by dsimp at t; omega)])⟩,
        fun w m => (climb1_ok d e2 w m).imp fun _ => .imp_left (.tail _)⟩⟩
    · exact List.forall_mem_cons.2 ⟨⟨_, .head _, fun _ _ => alone_ok u⟩, fun w m => (climb1_ok _ e2 w m).imp fun _ => .imp_left (.tail _)⟩
theorem climb_ok : ∀ n ht wd d {s r}, climb G sid l n ht wd d s = some r → ∀ z ∈ d, ∃ z' ∈ r.1,
    ∀ q c, q / 2 ^ ht = z.1 → Op ht q z.2 c → Op (ht + n) q z'.2 c
  | 0, _, _, _, _, _, e => by cases e; exact fun z m => ⟨z, m, fun _ _ _ => id⟩
  | n + 1, ht, wd, d, s, r, e => fun z m => by
    obtain ⟨r', u, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨h', m', a⟩ := climb1_ok d u z m
    obtain ⟨z', m'', b⟩ := climb_ok n _ _ _ e _ m'
    exact ⟨z', m'', fun q c t o => Nat.add_right_comm ht 1 n ▸ b q c (by rw [pow_succ, ← Nat.div_div_eq_div_mul, t]) (a q c t o)⟩
theorem pick_ok {t} : ∀ qs {cs}, pick t qs = some cs → List.Forall₂ (fun q c => ∃ h, (q, c, h) ∈ t) qs cs
  | [], _, e => by cases e; exact .nil
  | q :: qs, _, e => by
    obtain ⟨⟨q', c, h⟩, u, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    have w := List.find?_some u
    cases beq_iff_eq.1 w
    exact .cons ⟨h, List.mem_of_find?_eq_some u⟩ (pick_ok qs e2)
theorem openc_ok {nb N rt qs s r} (e : openc G sid l nb N rt qs s = some r) :
    List.Forall₂ (fun q c => Col (gr G) (dirs (lg N) q) ((nb + 87) / 88) rt c) qs r.1 := by
  obtain ⟨r1, a, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨r2, b, e⟩ := Option.bind_eq_some_iff.1 e
  split_ifs at e with p
  obtain ⟨cs, e2, rfl⟩ := Option.map_eq_some_iff.1 e
  refine (pick_ok _ e2).imp fun q c ⟨h, m⟩ => ?_
  obtain ⟨z, m', t⟩ := climb_ok (m := (nb + 87) / 88) _ _ _ _ b (q, h) (List.mem_map.2 ⟨_, m, rfl⟩)
  exact beq_iff_eq.1 (List.all_eq_true.1 p z m') ▸ zero_add (lg N) ▸ t q c (by simp) (readCols_ok _ a _ m)
end openings
end ByteValidator.SealLevels
