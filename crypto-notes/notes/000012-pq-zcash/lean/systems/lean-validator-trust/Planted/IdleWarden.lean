import Planted.EmptyReportWardens
/-! Takes bites. Once ready and the empty chain pass, a warden that never takes the payer's chain fails, whatever the closer holds. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator.PlantedCases
attribute [local irreducible] H
variable {α β : Type}
inductive All (s : Str) : Q α → Prop
  | done {a} : All s (.done a)
  | ask {p n k} : (∀ m ∈ n, m.c1 = s) → (∀ a, All s (k a)) → All s (.ask p n k)
/-- On each path all marks hold one string. -/
inductive One : Q α → Prop
  | all {s t} : All s t → One t
  | ask {p k} : (∀ a, One (k a)) → One (.ask p none k)
def mk : Q α → Option Mark | .ask _ n _ => n | _ => none
theorem All.go {s} : ∀ (l : List Ans) {t : Q α} (g), All s t → All s (t.go l g)
  | [], t, _, h => by cases t <;> exact h
  | _ :: _, _, _, .done => .done
  | _ :: l, _, _, .ask _ h => go l _ (h _)
theorem All.mk {s} {t : Q α} (h : All s t) : ∀ m ∈ mk t, m.c1 = s := by
  cases h with
  | done => nofun
  | ask m _ => exact m
theorem One.go : ∀ (l : List Ans) {t : Q α} (g), One t → ∃ s, ∀ j, ∀ m ∈ mk (t.go (l.take j) g), m.c1 = s
  | _, _, g, .all h => ⟨_, fun _ => (h.go _ g).mk⟩
  | [], _, _, .ask _ => ⟨[], fun _ => by rw [List.take_nil]; nofun⟩
  | _ :: l, _, _, .ask h => let ⟨s, e⟩ := go l _ (h _); ⟨s, fun | 0 => nofun | j + 1 => e j⟩
theorem All.bind {s} {t : Q α} {f : α → Q β} (h : All s t) (e : ∀ a, All s (f a)) : All s (t.bind f) := by
  induction h with
  | done => exact e _
  | ask m _ ih => exact .ask m ih
theorem One.bind {t : Q α} {f : α → Q β} (h : One t) (e : ∀ s a, All s (f a)) : One (t.bind f) := by
  induction h with
  | all h => exact .all (h.bind (e _))
  | ask _ ih => exact .ask ih
theorem All.play {s} {f : α → β} : ∀ t : Pg 0 α, All s (t.play (·.u.elim0) fun a => .done (f a))
  | .out _ => .done
  | .ask _ k => .ask nofun fun a => play (k a)
  | .press q _ => q.u.elim0
theorem All.chain {s a n} {e : Ans → Q α} (m : ∀ x ∈ n, x.c1 = s) (h : ∀ y, All s (e y)) : ∀ k i f r c p d, All s (chainQ a n e k i f r c p d)
  | 0, _, _, _, _, _, _ => .ask m h
  | k + 1, _, _, _, _, _, _ => .ask nofun fun _ => chain m h k _ _ _ _ _ _
theorem One.chain {a} {e : Ans → Q α} (h : ∀ y, One (e y)) : ∀ k i f r c p d, One (chainQ a none e k i f r c p d)
  | 0, _, _, _, _, _, _ => .ask h
  | k + 1, _, _, _, _, _, _ => .ask fun _ => chain h k _ _ _ _ _ _
theorem All.call {s a ro d n} {e : Ans → Q α} (m : ∀ x ∈ n, x.c1 = s) (h : ∀ y, All s (e y)) : All s (callQ a ro d n e) := .chain m h ..
theorem One.call {a ro d} {e : Ans → Q α} (h : ∀ y, One (e y)) : One (callQ a ro d none e) := .chain h ..
theorem One.press {U D hm z tn Y L} {q : Req U} {f : List Str → α} : One (press D 0 hm z tn Y L q fun y => .done (f y)) := by
  have o : ∀ {a b : Q α}, One a → One (if 0 = 0 then a else b) := fun h => h
  have i : ∀ {m : Mark}, ∀ x ∈ some m, x.c1 = m.c1 := by rintro _ _ ⟨⟩; rfl
  unfold ByteValidator.press
  exact o (.call fun _ => .all (.call i fun _ => .call i fun _ => .call i fun _ => .done))
theorem no_stall {V U T} {P : Play V U} (h : One P.t) (ω : Tape T) : ¬ P.Stall ω := fun ⟨_, _, ⟨_, ⟨i, _, a⟩, x⟩, ⟨_, ⟨j, _, b⟩, y⟩, n, _⟩ => by
  obtain ⟨s, e⟩ := h.go (.ofFn ω) fun _ => none
  have k : ∀ l, (P.next l).2 = mk (P.t.go l fun _ => none) := fun l => by unfold Play.next; cases P.t.go l fun _ => none <;> rfl
  exact n (x.trans ((e i _ (k _ ▸ a)).trans (y.trans (e j _ (k _ ▸ b))).symm))
attribute [local irreducible] press
/-- pay makes no call here; V never takes a paid list that parses as the payer's. -/
theorem idle {W : Warden} {c fl w x e} {z : Wd 32} {g0 : List (Pt × Ans)} (f : w.Fits c) (y : w.Y = vk z) (l : g0.length ≤ 2 ^ 40)
    (n : ∀ y ∈ g0, if y.1[0]! < 32 then y.1[0]! ≠ 4 else y.1[5]! ≠ 2) (p : W.pay c fl w = .done x) (rd : ∀ r, W.ready c fl r = some e)
    (lo : e.1 ≤ w.fee ∧ w.t ≤ e.2) (em : ∀ r, W.run c fl r (g0.lookup ·) [] ≠ none)
    (no : ∀ c' f r g bs x, W.run c' f r g bs ≠ none → w.Paid c bs → parse c bs ≠ parse c (W.wrap x [])) : ¬ Takes W := fun h => by
  obtain ⟨cl, h⟩ := h c fl w z z (choice inferInstance) g0 f y l n
  rw [Pr_one] at h
  · norm_num at h
  intro r
  refine ⟨⟨e, rd r, lo⟩, em r, ?_⟩
  show Pr _ < 1 / 2 - Pr _
  rw [Pr_zero, Pr_zero]
  · norm_num
  · refine fun ω => no_stall ?_ _
    clear l n em h
    induction g0 with
    | nil => rw [p]; exact One.press.bind fun _ _ => .play _
    | cons _ _ ih => exact .ask fun _ => ih
  · exact fun ω ⟨o, R, x, _, a, b, d, _⟩ => no _ _ _ _ _ x (a.2.trans_ne nofun) b d
/-- V takes the empty chain only. -/
theorem only_nil {W : Warden} {c} {w : Wallet} (h : ∀ c f r g bs, W.run c f r g bs ≠ none → bs = []) :
    ∀ c' f r g bs x, W.run c' f r g bs ≠ none → w.Paid c bs → parse c bs ≠ parse c (W.wrap x []) := fun _ _ _ _ _ _ a ⟨_, m, _, e, _⟩ => by
  cases h _ _ _ _ _ a; cases m; cases e
/-- V takes the empty chain, or chains that show a pair; the payer's chains show none. -/
theorem waiver {W : Warden} {c} {w : Wallet} (h : ∀ c' f r g bs, W.run c' f r g bs ≠ none → bs = [] ∨ ∃ ch ∈ parse c bs, Pair nmf (Claims.Pub c ⟨[], [], [], []⟩ ch))
    (k : ∀ x, ∀ ch ∈ parse c (W.wrap x []), ¬ Pair nmf (Claims.Pub c ⟨[], [], [], []⟩ ch)) :
    ∀ c' f r g bs x, W.run c' f r g bs ≠ none → w.Paid c bs → parse c bs ≠ parse c (W.wrap x []) := fun _ _ _ _ _ x a ⟨_, m, _, e, _⟩ q => by
  rcases h _ _ _ _ _ a with rfl | ⟨ch, i, p⟩
  · cases m; cases e
  · exact k x ch (q ▸ i) p
theorem go_fold {t : Q α} : ∀ (g0 : List (Pt × Ans)) (l : List Ans) g, g0.length ≤ l.length →
    ∃ g', (g0.foldr (fun y t => Q.ask y.1 none fun _ => t) t).go l g = t.go (l.drop g0.length) g'
  | [], _, g, _ => ⟨g, rfl⟩
  | _ :: r, _ :: l, _, h => go_fold r l _ (Nat.le_of_succ_le_succ h)
theorem marksLog {V T} {P : Play V 0} {g0 : List (Pt × Ans)} {m m' k} (t : P.t = g0.foldr (fun y t => Q.ask y.1 none fun _ => t) (.ask [] (some m) fun _ => .ask [] (some m') k))
    (l : g0.length + 1 < T) (ω : Tape T) : P.Marks ω m ∧ P.Marks ω m' := by
  have n : ∀ j ≤ T, ((List.ofFn ω).take j).length = j := fun j b => by simp [b]
  refine ⟨⟨g0.length, by omega, ?_⟩, g0.length + 1, l, ?_⟩
  · obtain ⟨g, e⟩ := go_fold (t := .ask [] (some m) fun _ => .ask [] (some m') k) g0 _ (fun _ => none) (n g0.length (by omega)).ge
    rw [Play.next, t, e, List.drop_of_length_le (n _ (by omega)).le]; rfl
  · obtain ⟨g, e⟩ := go_fold (t := .ask [] (some m) fun _ => .ask [] (some m') k) g0 ((List.ofFn ω).take (g0.length + 1)) (fun _ => none) (by rw [n _ l.le]; omega)
    obtain ⟨a, x⟩ := List.length_eq_one_iff.mp (show (((List.ofFn ω).take (g0.length + 1)).drop g0.length).length = 1 by rw [List.length_drop, n _ l.le]; omega)
    rw [Play.next, t, e, x]; rfl
/-- A limit of the statement: a payer defined by choice (or one that searches) marks a pair, which exists by counting: Takes then holds for ANY validator. -/
theorem stall_hole (W : Warden) (x : W.X × Req 1) : ∃ pay, Takes {W with pay := pay} := by
  obtain ⟨s, s', n, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun s : Str => (⟨H s, H_len s⟩ : Wd 64))
  refine ⟨fun _ _ _ => .ask [] (some ⟨0, [], s, [], [], none⟩) fun _ => .ask [] (some ⟨0, [], s', [], [], none⟩) fun _ => .done x,
    fun c fl w z tn L g0 _ _ l _ => ⟨fun _ => .out [], (Pr_zero fun r ⟨_, _, h⟩ => ?_).trans_le (by positivity)⟩⟩
  have k : ∀ {E E' : Tape (2 ^ 44) → Prop}, (∀ ω, E' ω) → ¬ Pr E < 1 / 2 - Pr E' := fun {E _} a b => by
    have : 0 ≤ Pr E := div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)
    rw [Pr_one a] at b; linarith
  exact k (fun ω => ⟨s, s', ⟨⟨0, [], s, [], [], none⟩, (marksLog (g0 := g0) (m' := ⟨0, [], s', [], [], none⟩) rfl (by omega) _).1, rfl⟩,
    ⟨⟨0, [], s', [], [], none⟩, (marksLog (g0 := g0) (m := ⟨0, [], s, [], [], none⟩) rfl (by omega) _).2, rfl⟩, n, congrArg (fun y : Wd 64 => y.1.take 60) e⟩) h
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.stall_hole
#print axioms ByteValidator.PlantedCases.idle
#print axioms ByteValidator.PlantedCases.waiver
