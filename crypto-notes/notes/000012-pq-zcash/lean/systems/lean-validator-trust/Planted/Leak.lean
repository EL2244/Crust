import Planted.GuardFamily
import Planted.IdleWarden
/-! An idle warden with ready and [] passing fails; a device that prints z fails, in the game of three parts. -/
open Finset Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator.PlantedCases
theorem heads : p0[0]! = 3 ∧ q0[0]! = 1 := by decide +kernel
attribute [local irreducible] H p0 q0 vk lk
noncomputable def idleW (W : Warden) : Warden := {gw W (fun _ bs => bs = []) (fun _ _ _ => True) with ready := fun _ _ _ => some (1, 1)}
theorem idle_fails (W : Warden) (f : w0.Fits c0) : ¬ Joined (idleW W) := fun s => by
  let a : Ans := choice inferInstance
  refine idle (W := idleW W) (fl := [ofS (a.out 144 0)]) (z := ⟨zero 32, rfl⟩) (g0 := [(p0, a), (q0, a)]) f rfl (by simp) (by rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> simp only [heads] <;> decide) rfl (fun _ => rfl)
    ⟨le_rfl, le_rfl⟩ (fun r => ?_) (only_nil fun c fl r g bs h => ?_) s.2.2.2.2.2.2.2.2
  · simp [idleW, gw, List.lookup, beq_false_of_ne pts.2.2.2.2, toS_ofS, c0]
  · obtain ⟨R, h⟩ := Option.ne_none_iff_exists'.mp h
    exact let ⟨_, _, _, _, _, _, _, _, x⟩ := gw_inv (W := W) (A := fun _ bs => bs = []) (t := fun _ _ _ => True) h; x
inductive Runs {α : Type} (M : Mark → Prop) (E : α → Prop) : ℕ → Q α → Prop
  | done {j a} : E a → Runs M E j (.done a)
  | ask {j p n k} : (∀ m ∈ n, M m) → (∀ a, Runs M E j (k a)) → Runs M E (j + 1) (.ask p n k)
section
variable {α : Type} {M : Mark → Prop} {E : α → Prop}
theorem Runs.go : ∀ (l : List Ans) {j} {t : Q α} (g), Runs M E j t → Runs M E (j - l.length) (t.go l g)
  | [], _, t, _, h => by cases t <;> exact h
  | _ :: _, _, _, _, .done e => .done e
  | a :: l, _, _, _, .ask _ h => by rw [List.length_cons, Nat.add_sub_add_right]; exact go l _ (h _)
theorem Runs.mono {j t} (h : Runs M E j t) : ∀ {i}, j ≤ i → Runs M E i t := by
  induction h with
  | done e => exact fun _ => .done e
  | ask m _ ih => intro i l; obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 _) l); exact .ask m fun a => ih a (by omega)
theorem Runs.top {j t} (h : Runs M E j t) : Runs M (fun _ => True) j t := by
  induction h with
  | done e => exact .done trivial
  | ask m _ ih => exact .ask m ih
theorem Runs.chain {a n e j} (m : ∀ x ∈ n, M x) (h : ∀ y, Runs M E j (e y)) : ∀ k i f r c p d, Runs M E (j + 1 + k) (chainQ a n e k i f r c p d)
  | 0, _, _, _, _, _, _ => .ask m h
  | k + 1, _, _, _, _, _, _ => .ask nofun fun _ => chain m h k _ _ _ _ _ _
theorem Runs.call {a ro d n e j} (l : d.length ≤ 320) (m : ∀ x ∈ n, M x) (h : ∀ y, Runs M E j (e y)) : Runs M E (j + 4) (callQ a ro d n e) :=
  (Runs.chain m h _ _ _ _ _ _ _).mono (by omega)
def leak : Device := ⟨fun z _ _ => (fun _ => [], fun _ => z, fun _ _ => []), fun _ => [], fun _ _ _ _ _ => ([], [], [])⟩
theorem Runs.press {U n hm} {z tn : Wd 32} {Y L} {q : Req U} {e j} (m : ∀ x : Mark, x.m = q.m → M x)
    (h : ∀ y : List Str, (y[1]! = if n < 5 then z.1 else []) → Runs M E j (e y)) : Runs M E (j + 16) (press leak n hm z tn Y L q e) := by
  have o : ∀ {c : Prop} [Decidable c] {a b : Q α} {i}, Runs M E i a → Runs M E i b → Runs M E i (ite c a b) := fun a b => by split <;> assumption
  unfold ByteValidator.press
  refine o (.call ?_ nofun fun a => ?_) (.ask nofun fun _ => .ask nofun fun _ => .ask nofun fun _ => .ask nofun fun _ => ?_)
  · simp [zf, zero, z.2, tn.2, q.ty.2, q.k.2, q.m.2, q.aux.2]
  all_goals
    refine .call ?_ (by rintro _ ⟨⟩; exact m _ rfl) fun a => .call ?_ (by rintro _ ⟨⟩; exact m _ rfl) fun b =>
      .call ?_ (by rintro _ ⟨⟩; exact m _ rfl) fun c => h _ ?_
    · simp only [List.length_append, le_len, zero, List.length_replicate, q.ty.2, q.m.2, List.length_take, H_len]; omega
    · simp only [List.length_append, le_len, zero, List.length_replicate, q.ty.2, q.m.2, List.length_take, H_len, List.length_drop, (a 0).2]; omega
    · simp only [List.length_append, le_len, zero, List.length_replicate, q.ty.2, q.m.2, List.length_take, H_len, List.length_drop, (b 0).2]; omega
    by_cases l : n < 5
    · simp only [l, if_true]; rfl
    · simp only [l, if_false]; rfl
end
theorem G_mono {V U T} (P : Play V U) (ω : Tape T) {p a n} (h : P.G ω n p = some a) : ∀ k, P.G ω (n + k) p = some a
  | 0 => h
  | k + 1 => by rw [← Nat.add_assoc, Play.G, G_mono P ω h k]; rfl
theorem more {V U} (P : Play V U) {p q M} {E : Ans → Ans → Out V → Prop} {f : Ans → Ans → Q (Out V)}
    (t : P.t = .ask [] none fun _ => .ask p none fun a => .ask q none fun b => f a b) (hp : p ≠ []) (hq : q ≠ []) (pq : q ≠ p) (u : ∀ a b, Runs M (E a b) 16 (f a b))
    (ω : Tape 19) : (∃ a b o, E a b o ∧ (P.t.go (.ofFn ω) fun _ => none) = .done o ∧ P.G ω 19 p = some a ∧ P.G ω 19 q = some b) ∧ ∀ n, P.Marks ω n → M n := by
  constructor
  · obtain ⟨x, a, b, l, e⟩ : ∃ x a b l, List.ofFn ω = x :: a :: b :: l := ⟨_, _, _, _, by rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]⟩
    have n : l.length = 16 := by have := congrArg List.length e; simp only [List.length_ofFn, List.length_cons] at this; omega
    obtain ⟨g, d⟩ : ∃ g, (P.t.go (.ofFn ω) fun _ => none) = (f a b).go l g := ⟨_, by simp only [t, e, Q.go, hp, hq, pq, if_false, Option.getD_none]; rfl⟩
    have r := (u a b).go l g
    rw [n, ← d] at r
    have x1 : P.G ω 3 p = some a := by simp only [Play.G, Play.pt, Play.next, t, e]; simp [Q.go, hp.symm]
    have x2 : P.G ω 3 q = some b := by simp only [Play.G, Play.pt, Play.next, t, e]; simp [Q.go, hq.symm, pq.symm]
    generalize P.t.go _ _ = s at r
    cases r; exact ⟨a, b, _, ‹_›, rfl, G_mono P ω x1 16, G_mono P ω x2 16⟩
  · rintro m ⟨j, -, e⟩
    have := (show Runs M (fun _ => True) 19 P.t from t ▸ .ask nofun fun _ => .ask nofun fun a => .ask nofun fun b => (u a b).top).go ((List.ofFn ω).take j) fun _ => none
    unfold Play.next at e
    generalize P.t.go _ _ = t at this e
    generalize 19 - _ = i at this
    cases this with
    | done => cases e
    | ask x => exact x _ e
attribute [local irreducible] press
variable {W : Warden} (S : Rig W) (q1 : Req 1) (o : Str → List Str × Claims)
/-- The thief presses once, BEFORE V's coins, on the request q1, and builds blocks and names from message 2. -/
def thief : World W 1 := ⟨.ask S.p fun a => .out ⟨S.h a, fun _ => .ask S.q fun b => .press q1 fun y => .out (c0, ⟨S.fl a b, S.hh a b⟩, fun _ => .out (o y[1]!))⟩, 19, 2 ^ 20⟩
/-- W takes o z (it asks for z), a spend from an account on vk z under another txid than q1's; o [] names nothing. -/
theorem leak_fails (d : W.dev = fun _ => leak) (n0 : (o []).2.accts = []) (p0 : (parse c0 (o []).1).isSome) (a : ∀ z : Wd 32, S.Acc (o z).1 ∧ ∀ ch ∈ parse c0 (o z).1,
    (o z).2.Fits ∧ (o z).2.Thf c0 ch fun Y m => Y = vk z ∧ m ≠ q1.m) (X) (e : X = thief S q1 o) (h : 2 * X.pr 3 Play.Shade + X.short 6 + X.wide 6 true ≤ 1 / 2) :
    ¬ Bounds W := fun s => by
  subst e
  have run := fun n r (k : Keys 1) σ (ω : Tape 19) => more (pl (thief S q1 o) n r k σ) (M := fun m => m.m = q1.m)
    (E := fun a b x => x = ⟨c0, S.fl a b, (o (if n < 5 then (k q1.u).1.1 else [])).1, (o (if n < 5 then (k q1.u).1.1 else [])).2⟩)
    (f := fun a b => press (W.dev (S.h a)) n (S.h a) (k q1.u).1 (k q1.u).2.1 (wrd n k q1.u) (σ q1) q1 fun y => .done ⟨c0, S.fl a b, (o y[1]!).1, (o y[1]!).2⟩)
    rfl S.hp S.hq S.pq (fun a b => by rw [d]; exact Runs.press (j := 0) (fun _ => id) fun y h => .done (by rw [h])) ω
  have lo : ∀ n < 5, (thief S q1 o).thf n = 1 := fun n l => pr_one _ n fun r k σ ω => by
    obtain ⟨⟨x, y, _, rfl, g, i, j⟩, m⟩ := run n r k σ ω
    rw [if_pos l] at g
    obtain ⟨R, e⟩ := Option.ne_none_iff_exists'.mp ((a (k q1.u).1).1 _ _ r _ i j)
    refine ⟨_, R, ⟨g, e⟩, fun ch c => ?_⟩
    obtain ⟨f, b, b1, v, v1, v2, z, z1, i, i1, dd, d1, d2⟩ := (a (k q1.u).1).2 ch c
    exact ⟨f, b, b1, v, v1, v2, z, z1, i, i1, dd, d1, fun p l' => (d2 p l').imp_right (Or.imp_right fun ⟨Y, t, e, y, w⟩ =>
      ⟨Y, t, e, q1.u, y.trans (if_pos (by omega)).symm, fun x i => .inr fun e => w (e.symm.trans (m x i))⟩)⟩
  have hi : ∀ n, 5 ≤ n → (thief S q1 o).thf n = 0 := fun n l => pr_zero _ n fun r k σ ω ⟨x, R, e, t⟩ => by
    obtain ⟨⟨_, _, _, rfl, g, -⟩, -⟩ := run n r k σ ω
    rw [if_neg (by omega)] at g
    cases g.symm.trans e.1
    obtain ⟨ch, c⟩ := Option.isSome_iff_exists.mp p0
    obtain ⟨_, i, _⟩ := (t ch c).2
    exact absurd (n0 ▸ i) nofun
  have := ((s 1 (thief S q1 o) (Nat.two_pow_pos 20)).2.2 1 ⟨0, by split <;> simp, fun _ => trivial⟩).1
  rw [World.gaps, lo 0 (by decide), lo 1 (by decide), lo 2 (by decide), lo 3 (by decide), lo 4 (by decide), hi 5 (by decide), hi 6 (by decide),
    show ((thief S q1 o).T : ℝ) = (19 : ℕ) from rfl, show ((thief S q1 o).N : ℝ) = (2 ^ 20 : ℕ) from rfl] at this
  norm_num at this; linarith
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.idle_fails
#print axioms ByteValidator.PlantedCases.leak_fails
