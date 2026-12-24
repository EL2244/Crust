import Acceptance.AcceptanceProofs.Completeness
import Acceptance.AcceptanceProofs.Reach
import Validator.ValidatorProofs.Trans
/-! Trees in the log and their openings. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator.SealLevels
/-- Calls of G'; those that are no rounds. -/
def Gp (p : Pt) : Prop := 32 ≤ p[0]!
def Qt (p : Pt) : Prop := Gp p ∧ kd p ≠ 2
variable {g h : Log} {sid : Str} {Q : Log → Prop} {n : ℕ} {ε : ℝ}
theorem gp_G {b} (l : b < 32) (k ht j ix C D) : Gp (gp k ht j b ix C D) := show 32 ≤ (b + 32) % 256 by omega
theorem dig_len {p s} (e : dig g p = some s) : s.length = 32 := let ⟨k, u, _⟩ := gr_of e; u ▸ k.2
theorem r_dig {k} (u : k % 16 ≠ 2) (ht j ix C D) : Reach Qt (fun h => ∃ s, dig h (gp k ht j 0 ix C D) = some s) 1 g 0 :=
  (Reach.call _).mono (fun _ e => e ▸ ⟨gp_G (by decide) .., gp_kd ▸ u⟩) fun _ _ ⟨a, e⟩ => ⟨_, congrArg (Option.map lab) e⟩
theorem r_drain : ∀ n st ix b g, Reach Qt (fun h => ∃ s, drain h n st ix b = some (s, ix + n, b.drop (64 * n))) n g 0
  | 0, _, _, _, _ => .here ⟨_, rfl⟩
  | n + 1, st, ix, b, g => ((r_dig (k := 1) (by decide) 0 0 ix st (b.take 64)).sure (fun _ => id) le_rfl fun _ _ ⟨s, e⟩ =>
    (r_drain n s (ix + 1) (b.drop 64) _).imp fun _ x ⟨t, u⟩ => ⟨t, by
      rw [drain, (Sq.sd _).mono x.1 e, Option.bind_some, u, List.drop_drop, Nat.add_right_comm, Nat.mul_succ, Nat.add_comm 64]; rfl⟩).le (by omega) le_rfl
theorem r_col (l q) : ∀ n f (s c : Str) g, s.length = 32 → Reach Qt (fun h => ∃ t : Str, colDig h l q n f s c = some t ∧ t.length = 32) n g 0
  | 0, _, _, _, _, x => .here ⟨_, rfl, x⟩
  | n + 1, f, s, c, g, _ => ((r_dig (k := 4 + 16 * l) (by omega) n f q s (c.take 88)).sure (fun _ => id) le_rfl fun _ _ ⟨s, e⟩ =>
    (r_col l q n 0 s (c.drop 88) _ (dig_len e)).imp fun _ x ⟨t, u, v⟩ => ⟨t, by
      rw [colDig, (Sq.sd _).mono x.1 e, Option.bind_some, u], v⟩).le (by omega) le_rfl
variable (g sid) (l : ℕ)
/-- b holds the parents of the w nodes a; n more heights lead to rt. -/
def Par (ht w : ℕ) (a : ℕ → Str) (x : ℕ) (b : Str) : Prop := node g sid l ht x (a (2 * x)) (if 2 * x + 1 < w then a (2 * x + 1) else zero 32) = some b
def Up (rt : Str) : ℕ → ℕ → ℕ → (ℕ → Str) → Prop
  | 0, _, w, a => ∀ x < w, a x = rt
  | n + 1, ht, w, a => ∃ b : ℕ → Str, (∀ x < (w + 1) / 2, Par g sid l (ht + 1) w a x (b x)) ∧ Up rt n (ht + 1) ((w + 1) / 2) b
def Built (t : Tr) (rt : Str) : Prop := ∃ a : ℕ → Str, (∀ q < t.N, colDig g t.l q ((t.nb + 87) / 88) 1 sid (t.at q) = some (a q) ∧ (a q).length = 32) ∧
  Up g sid t.l rt (lg t.N) 0 t.N a
variable {g sid l}
theorem Up.mono (u : g.Le h) {rt} : ∀ {n ht w a}, Up g sid l rt n ht w a → Up h sid l rt n ht w a
  | 0, _, _, _ => id
  | _ + 1, _, _, _ => .imp fun _ x => ⟨fun y z => (Sq.sd _).mono u (x.1 y z), x.2.mono u⟩
theorem Built.mono (u : g.Le h) {t rt} : Built g sid t rt → Built h sid t rt :=
  .imp fun _ x => ⟨fun q z => (x.1 q z).imp_left ((Sq.col' _ _ _ _ _ _).mono u), x.2.mono u⟩
theorem r_all {P : ℕ → Str → Log → Prop} (m : ∀ i s g h, g.Le h → P i s g → P i s h) (N) (t : ∀ i < N, ∀ h, Reach Qt (fun h => ∃ s, P i s h) n h 0) :
    Reach Qt (fun h => ∃ a : ℕ → Str, ∀ i < N, P i (a i) h) (N * n) g 0 :=
  ((Reach.all (P := fun i h => ∃ s, P i s h) (fun i g h u => .imp fun s => m i s g h u) (List.range N) g fun i x h _ => t i (List.mem_range.1 x) h).imp
    fun _ _ x => by choose! a y using x; exact ⟨a, fun i z => y i (List.mem_range.2 z)⟩).le (by simp) le_rfl
theorem r_up (N) : ∀ n ht w a g, w ≤ 2 ^ n → w ≤ N → (∀ x < w, (a x : Str).length = 32) →
    Reach Qt (fun h => ∃ rt : Str, rt.length = 32 ∧ Up h sid l rt n ht w a) (N * n) g 0
  | 0, _, w, a, _, x, _, y => .here (if z : 0 < w then ⟨a 0, y 0 z, fun i u => by rw [show i = 0 by omega]⟩ else ⟨zero 32, zero_len _, fun i u => by omega⟩)
  | n + 1, ht, w, a, g, x, z, _ => ((r_all (P := fun i s h => Par h sid l (ht + 1) w a i s) (fun _ _ _ _ u => (Sq.sd _).mono u) ((w + 1) / 2)
      fun _ _ _ => r_dig (by omega) ..).sure (fun _ => id) le_rfl fun _ _ ⟨b, e⟩ =>
    (r_up N n (ht + 1) _ b _ (by omega) (by omega) fun i u => dig_len (e i u)).imp fun _ u ⟨rt, v, y⟩ =>
      ⟨rt, v, b, fun i o => (Sq.sd _).mono u.1 (e i o), y⟩).le (by rw [Nat.mul_succ N]; omega) le_rfl
theorem lg_le {N} (x : N ≤ 2 ^ 26) : lg N ≤ 26 := lg_eq N ▸ (Nat.clog_le_iff_le_pow one_lt_two).2 x
theorem r_tree (hs : sid.length = 32) {t : Tr} (o : t.Ok) : Reach Qt (fun h => ∃ rt : Str, rt.length = 32 ∧ Built h sid t rt) (2 ^ 26 * 38) g 0 :=
  ((r_all (P := fun q s h => colDig h t.l q ((t.nb + 87) / 88) 1 sid (t.at q) = some s ∧ s.length = 32)
      (fun _ _ _ _ u => .imp_left ((Sq.col' _ _ _ _ _ _).mono u)) t.N fun _ _ _ => r_col _ _ _ _ _ _ _ hs).sure (fun _ => id) le_rfl fun _ _ ⟨a, e⟩ =>
    (r_up t.N (lg t.N) 0 t.N a _ (lg_eq _ ▸ Nat.le_pow_clog one_lt_two _) le_rfl fun i u => (e i u).2).imp fun _ u ⟨rt, v, y⟩ =>
      ⟨rt, v, a, fun i z => (e i z).imp_left ((Sq.col' _ _ _ _ _ _).mono u.1), y⟩).le (by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul o.1 (by have := lg_le o.1; have := o.2.1; omega)) le_rfl
section
variable {ht w : ℕ} {a b : ℕ → Str} (e : ∀ x < (w + 1) / 2, Par g sid l ht w a x (b x)) (la : ∀ x < w, (a x).length = 32)
include e la
theorem alone_ex {x} (u : x < w) : ∃ s : Str, s.length ≤ 32 ∧ ∀ r, alone g sid l ht w x (a x) (s ++ r) = some (b (x / 2), r) := by
  have p := e (x / 2) (by omega)
  rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
  · have z : 2 * y ^^^ 1 = 2 * y + 1 := Nat.xor_one_of_even (even_two_mul y)
    rw [Par, show 2 * y / 2 = y by omega] at p
    by_cases c : 2 * y + 1 < w
    · refine ⟨a (2 * y + 1), (la _ c).le, fun r => ?_⟩
      rw [if_pos c] at p
      simp only [alone, z, c, if_true, List.take_left' (la _ c), List.drop_left' (la _ c), la _ c, Nat.mul_mod_right, show 2 * y / 2 = y by omega, p, Option.map_some]
    · refine ⟨[], by simp, fun r => ?_⟩
      rw [if_neg c] at p
      simp only [alone, z, c, if_true, if_false, zero_len, Nat.mul_mod_right, show 2 * y / 2 = y by omega, p, Option.map_some, List.nil_append]
  · have z : 2 * y + 1 ^^^ 1 = 2 * y := Nat.xor_one_of_odd (odd_two_mul_add_one y)
    have c : 2 * y < w := by omega
    rw [Par, show (2 * y + 1) / 2 = y by omega, if_pos u] at p
    refine ⟨a (2 * y), (la _ c).le, fun r => ?_⟩
    simp only [alone, z, c, if_true, List.take_left' (la _ c), List.drop_left' (la _ c), la _ c, show ¬ (2 * y + 1) % 2 = 0 by omega, if_false,
      show (2 * y + 1) / 2 = y by omega, p, Option.map_some]
theorem climb1_ex : ∀ d : List ℕ, (∀ x ∈ d, x < w) → ∃ (s : Str) (d' : List ℕ), (s.length ≤ 32 * d.length ∧ d'.length ≤ d.length ∧ ∀ x ∈ d', x < (w + 1) / 2) ∧
    ∀ r, climb1 g sid l ht w (d.map fun x => (x, a x)) (s ++ r) = some (d'.map fun x => (x, b x), r)
  | [], _ => ⟨[], [], by simp, fun _ => by simp [climb1]⟩
  | [x], u => by
    have := u x (.head _)
    obtain ⟨s, v, y⟩ := alone_ex e la this
    exact ⟨s, [x / 2], ⟨v, le_rfl, by simp; omega⟩, fun r => by simp [climb1, y]⟩
  | x :: y :: d, u => by
    have := u x (.head _)
    by_cases c : x % 2 = 0 ∧ y = x + 1
    · obtain ⟨s, d', v, z⟩ := climb1_ex d fun i m => u i (.tail _ (.tail _ m))
      have p := e (x / 2) (by omega)
      rw [Par, show 2 * (x / 2) = x by omega, ← c.2, if_pos (u y (.tail _ (.head _)))] at p
      exact ⟨s, x / 2 :: d', ⟨by simp; omega, by simp; omega, List.forall_mem_cons.2 ⟨by omega, v.2.2⟩⟩, fun r => by
        simp only [List.map_cons, climb1, if_pos c, p, z, Option.bind_some, Option.map_some]⟩
    · obtain ⟨s, d', v, z⟩ := climb1_ex (y :: d) fun i m => u i (.tail _ m)
      obtain ⟨s', v', p⟩ := alone_ex e la this
      exact ⟨s' ++ s, x / 2 :: d', ⟨by simp at v ⊢; omega, by simp at v ⊢; omega, List.forall_mem_cons.2 ⟨by omega, v.2.2⟩⟩, fun r => by
        rw [List.map_cons] at z
        simp only [List.map_cons, climb1, if_neg c, List.append_assoc, p, z, Option.bind_some, Option.map_some]⟩
end
theorem climb_ex {rt} : ∀ n ht w a (d : List ℕ), Up g sid l rt n ht w a → (∀ x < w, (a x : Str).length = 32) → (∀ x ∈ d, x < w) →
    ∃ (s : Str) (d' : List (ℕ × Str)), (s.length ≤ 32 * d.length * n ∧ ∀ z ∈ d', z.2 = rt) ∧ ∀ r, climb g sid l n ht w (d.map fun x => (x, a x)) (s ++ r) = some (d', r)
  | 0, _, _, _, d, u, _, y => ⟨[], _, ⟨le_rfl, List.forall_mem_map.2 fun x m => u x (y x m)⟩, fun _ => rfl⟩
  | n + 1, ht, w, a, d, ⟨b, e, u⟩, x, y => by
    obtain ⟨s, d', v, z⟩ := climb1_ex e x d y
    obtain ⟨s', d'', v', z'⟩ := climb_ex n _ _ b d' u (fun i o => dig_len (e i o)) v.2.2
    refine ⟨s ++ s', d'', ⟨?_, v'.2⟩, fun r => by rw [climb, List.append_assoc, z, Option.bind_some, z']⟩
    have := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 32 v.2.1)
    rw [List.length_append, Nat.mul_succ]; omega
theorem ins_ok (x) : ∀ l, (ins x l).length ≤ l.length + 1 ∧ ∀ y, y ∈ ins x l ↔ y = x ∨ y ∈ l
  | [] => by simp [ins]
  | z :: l => by
    have := ins_ok x l
    rw [ins]; split_ifs with a b
    exacts [by simp, by simp [b], by simp [this, or_left_comm]]
theorem sort_ok : ∀ l : List ℕ, (l.foldr ins []).length ≤ l.length ∧ ∀ y, y ∈ l.foldr ins [] ↔ y ∈ l
  | [] => by simp
  | x :: l => ⟨(ins_ok x _).1.trans (Nat.succ_le_succ (sort_ok l).1), fun y => by rw [List.foldr_cons, (ins_ok x _).2, (sort_ok l).2, List.mem_cons]⟩
theorem pick_ex {d : List ℕ} (c a : ℕ → Str) : ∀ qs : List ℕ, (∀ q ∈ qs, q ∈ d) → pick (d.map fun q => (q, c q, a q)) qs = some (qs.map c)
  | [], _ => rfl
  | q :: qs, u => by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨q, u q (.head _), beq_self_eq_true q⟩ : (d.find? (· == q)).isSome)
    obtain rfl : y = q := by simpa using List.find?_some e
    rw [pick, List.find?_map, pick_ex c a qs fun i m => u i (.tail _ m)]
    exact congrArg (fun o => (Option.map _ o).bind _) e
theorem open_ex {t : Tr} {rt} (o : t.Ok) (b : Built g sid t rt) {qs : List ℕ} (u : ∀ q ∈ qs, q < t.N) :
    ∃ s : Str, s.length ≤ 16 * (116 * qs.length) ∧ ∀ r, openc g sid t.l t.nb t.N rt qs (s ++ r) = some (qs.map t.at, r) := by
  obtain ⟨a, e, b⟩ := b
  obtain ⟨x, y⟩ := sort_ok qs
  have rd : ∀ d : List ℕ, (∀ q ∈ d, q < t.N) → ∀ r, readCols g sid t.l t.nb d (d.flatMap t.col ++ r) = some (d.map fun q => (q, t.at q, a q), r) := fun d => by
    induction d with
    | nil => exact fun _ _ => rfl
    | cons q d ih =>
      intro v r
      have := (e q (v q (.head _))).1
      rw [Tr.at] at this
      simp only [readCols, List.flatMap_cons, List.append_assoc, List.take_left' (o.2.2 q), List.drop_left' (o.2.2 q), o.2.2 q, if_true, this,
        ih fun i m => v i (.tail _ m), Option.bind_some, Option.map_some, List.map_cons, Tr.at]
  obtain ⟨s, d', v, z⟩ := climb_ex _ _ _ a _ b (fun i m => (e i m).2) fun q m => u q ((y q).1 m)
  refine ⟨(qs.foldr ins []).flatMap t.col ++ s, ?_, fun r => ?_⟩
  · have p := Nat.mul_le_mul (Nat.mul_le_mul_left 32 x) (lg_le o.1)
    have q := Nat.mul_le_mul x o.2.1
    simp only [List.length_append, List.length_flatMap, o.2.2, List.map_const', List.sum_replicate, smul_eq_mul]; omega
  · rw [openc, List.append_assoc, rd _ fun q m => u q ((y q).1 m), Option.bind_some, List.map_map]
    refine (congrArg (Option.bind · _) (z r)).trans ?_
    rw [Option.bind_some, if_pos (List.all_eq_true.2 fun i m => beq_iff_eq.2 (v.2 i m)), pick_ex _ _ _ fun q m => (y q).2 m]; rfl
end ByteValidator.SealLevels
