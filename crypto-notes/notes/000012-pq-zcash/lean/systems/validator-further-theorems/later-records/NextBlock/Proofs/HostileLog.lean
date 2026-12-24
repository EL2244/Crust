import NextBlock.Proofs.SureTrees
import Acceptance.AcceptanceProofs.TreeMachine
import Authority.AuthorityProofs.Fair
/-! Under a hostile log: rare events of the log of any T calls; sure trees. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems _root_.ByteValidator.Core
/-- The log of any T calls meets B with chance ε T at most. -/
def Rare (B : Log → Prop) (ε : ℕ → ℝ) : Prop := ∀ (ask : List Ans → Pt) T, (U (Tape T)).P (fun ω => B (Core.tab ask ω T)) ≤ ε T
variable {B B' : Log → Prop} {ε ε' : ℕ → ℝ} {g h : Log} {δ : ℝ}
theorem Rare.mono (x : Rare B ε) (b : ∀ g, B' g → B g) (e : ∀ T, ε T ≤ ε' T) : Rare B' ε' := fun a T => (Law.P_mono _ fun _ => b _).trans ((x a T).trans (e T))
theorem Rare.or (x : Rare B ε) (y : Rare B' ε') : Rare (fun g => B g ∨ B' g) fun T => ε T + ε' T := fun a T => (Law.P_or ..).trans (add_le_add (x a T) (y a T))
theorem Pot.rare {φ} (x : Pot B φ δ) : Rare B fun T => φ (fun _ => none) + T * δ := fun ask T => by
  have : ∀ n ≤ T, (U (Tape T)).E (fun ω => φ (Core.tab ask ω n)) ≤ φ (fun _ => none) + n * δ := fun n => by
    induction n with
    | zero => exact fun _ => (Law.E_const _ (φ fun _ => none)).trans_le (by simp)
    | succ n ih =>
      intro l
      have e : ∀ ω : Tape T, Core.tab ask ω (n + 1) = Log.put (Core.tab ask ω n) (Core.pt ask ω n) (ω ⟨n, l⟩) := fun ω => funext fun p => by
        rw [Core.tab, show (List.ofFn ω)[n]? = some (ω ⟨n, l⟩) by simp [show n < T from l], Log.put]; congr
      simp only [e]
      refine (fresh ⟨n, l⟩ (fun ω a => φ (Log.put (Core.tab ask ω n) (Core.pt ask ω n) a)) fun _ _ s => by rw [s.tab, s.pt]).trans_le
        ((Law.E_mono _ fun ω => x.step _ _).trans ?_)
      rw [Law.E_add, Law.E_const]
      have := ih (by omega)
      push_cast; linarith
  exact (Law.E_mono _ fun ω => ind_le (x.pos _) (x.one _)).trans (this T le_rfl)
theorem put_old {p} (u : g p ≠ none) (a) : g.put p a = g := funext fun q => by
  by_cases e : p = q
  · subst e; obtain ⟨b, v⟩ := Option.ne_none_iff_exists'.1 u; exact (g.le_put p a p b v).trans v.symm
  · exact Log.put_ne e a
/-- Some asked point has a bad answer. -/
theorem rare_one (Z : Pt → Ans → Prop) (z : ∀ p, (U Ans).P (Z p) ≤ δ) : Rare (fun g => ∃ p a, g p = some a ∧ Z p a) fun T => T * δ := fun ask T =>
  (Law.P_mono _ fun ω ⟨_, _, e, y⟩ => let ⟨j, _, u, v, _⟩ := tab_src e; ⟨j, u ▸ v ▸ y⟩).trans
    ((union (fun j ω => Z (Core.pt ask ω j)) (fun _ _ _ s => by rw [s.pt]) fun _ _ => z _).trans_eq (by simp))
/-- Two asked points show one label. -/
theorem rare_clash {L : Type} (lb : Pt → Ans → L) (z : ∀ p k, (U Ans).P (lb p · = k) ≤ δ) :
    Rare (fun g => ∃ p q a b, p ≠ q ∧ g p = some a ∧ g q = some b ∧ lb p a = lb q b) fun T => T ^ 2 * δ := fun ask T => by
  refine (Law.P_mono _ fun ω => ?_).trans ((union (fun j ω a => ∃ i ∈ ({i | i < j} : Finset (Fin T)), lb (Core.pt ask ω j) a = lb (Core.pt ask ω i) (ω i))
    (fun j _ _ s => funext fun a => propext (exists_congr fun i => and_congr_right fun m => ?_)) (δ := fun _ => T * δ) fun j ω => ?_).trans_eq (by simp; ring))
  · rintro ⟨p, q, a, b, n, x, y, e⟩
    obtain ⟨i, -, rfl, rfl, -⟩ := tab_src x
    obtain ⟨j, -, rfl, rfl, -⟩ := tab_src y
    rcases lt_trichotomy i j with l | rfl | l
    exacts [⟨j, i, by simpa, e.symm⟩, absurd rfl n, ⟨i, j, by simpa, e⟩]
  · have l : i.1 < j.1 := (mem_filter.1 m).2
    rw [s.pt, (s.mono l.le).pt, s i l]
  · refine (Law.P_exists ..).trans ((sum_le_card_nsmul _ _ _ fun i _ => z _ _).trans ((nsmul_eq_mul _ _).trans_le ?_))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin T)) ((Law.P_nonneg _ _).trans (z [] (lb [] default)))
/-- Disjoint families of points: one of them is asked whole, and all its answers are bad. Only families that were touched count. -/
theorem rare_fam {ι : Type} [Fintype ι] (w : ι → ℕ → Pt) (M : ι → ℕ) (Z : ι → Ans → Prop) (q : ι → ℝ) (m0 : ∀ i, 0 < M i) (z : ∀ i, (U Ans).P (Z i) ≤ q i)
    (d : ∀ i, q i ^ M i ≤ δ) (d0 : 0 ≤ δ) (inj : ∀ i i', ∀ j < M i, ∀ j' < M i', w i j = w i' j' → i = i' ∧ j = j') :
    Rare (fun g => ∃ i, ∀ j < M i, ∃ a, g (w i j) = some a ∧ Z i a) fun T => T * δ := by
  let f := fun i (g : Log) j => (g (w i j)).elim (q i) fun a => ind (Z i a)
  let t := fun i (g : Log) => ind (∃ j < M i, g (w i j) ≠ none) * ∏ j ∈ range (M i), f i g j
  have f0 : ∀ i g j, 0 ≤ f i g j := fun i g j => by
    simp only [f]; cases g (w i j); exacts [(Law.P_nonneg _ _).trans (z i), ind_nonneg _]
  have t0 : ∀ i g, 0 ≤ t i g := fun i g => mul_nonneg (ind_nonneg _) (prod_nonneg fun j _ => f0 i g j)
  refine (Pot.rare (φ := fun g => ∑ i, t i g) (δ := δ) ⟨fun g => sum_nonneg fun i _ => t0 i g, fun g y => y.elim fun i x => le_trans (le_of_eq ?_)
    (single_le_sum (fun i _ => t0 i g) (mem_univ i)), fun g p => ?_⟩).mono (fun _ => id) fun T => by simp [t, ind]
  swap
  · obtain ⟨_, e, -⟩ := x 0 (m0 i)
    simp only [t]
    rw [ind_pos ⟨0, m0 i, by rw [e]; nofun⟩, one_mul, prod_eq_one fun j m => by obtain ⟨a, u, v⟩ := x j (mem_range.1 m); simp only [f, u]; exact ind_pos v]
  have far : ∀ i a, (∀ j < M i, p ≠ w i j) → t i (g.put p a) = t i g := fun i a n => congrArg₂ (· * ·)
    (congrArg ind (propext (exists_congr fun j => and_congr_right fun l => by rw [Log.put_ne (n j l)]))) (prod_congr rfl fun j m => by simp only [f, Log.put_ne (n j (mem_range.1 m))])
  by_cases c : g p = none ∧ ∃ i, ∃ j < M i, p = w i j
  swap
  · refine (Law.E_le _ fun a => le_of_eq ?_).trans (le_add_of_nonneg_right d0)
    by_cases u : g p = none
    exacts [sum_congr rfl fun i _ => far i a fun j l e => c ⟨u, i, j, l, e⟩, by rw [put_old u]]
  obtain ⟨u, i, j, l, rfl⟩ := c
  have e : ∀ a, ∑ k, t k (g.put (w i j) a) ≤ ind (Z i a) * ∏ k ∈ (range (M i)).erase j, f i g k + ∑ k ∈ univ.erase i, t k g := fun a => by
    rw [← add_sum_erase _ _ (mem_univ i)]
    refine add_le_add ((mul_le_of_le_one_left (prod_nonneg fun j _ => f0 _ _ j) (ind_le_one _)).trans_eq ?_)
      (sum_congr rfl fun k m => far k a fun j' l' e => (mem_erase.1 m).1 (inj _ _ j l j' l' e).1.symm).le
    rw [← mul_prod_erase _ _ (mem_range.2 l)]
    exact congrArg₂ _ (by simp only [f, Log.put_self u]; rfl) (prod_congr rfl fun k m => by
      simp only [f, Log.put_ne fun e => (mem_erase.1 m).1 (inj _ _ j l k (mem_range.1 (mem_erase.1 m).2) e).2.symm])
  refine (Law.E_mono _ e).trans ?_
  rw [Law.E_add, Law.E_mul', Law.E_const, ← add_sum_erase _ _ (mem_univ i), add_right_comm]
  refine add_le_add_left ((mul_le_mul_of_nonneg_right (z i) (prod_nonneg fun j _ => f0 _ _ j)).trans ?_) _
  rw [show q i = f i g j by simp only [f, u]; rfl, mul_prod_erase _ _ (mem_range.2 l)]
  by_cases y : ∃ j < M i, g (w i j) ≠ none
  · simp only [t, ind_pos y, one_mul]; exact le_add_of_nonneg_right d0
  · rw [prod_congr rfl fun k m => (by simp only [f, by_contra fun n => y ⟨k, mem_range.1 m, n⟩]; rfl : f i g k = q i), prod_const, card_range]
    exact (d i).trans (le_add_of_nonneg_left (t0 i g))
variable {α : Type} {S : Pt → Prop}
theorem Reach.nonneg {Q} : ∀ {n g ε}, Reach S Q n g ε → 0 ≤ ε
  | 0, _, _, x => (ind_nonneg _).trans x
  | _ + 1, _, _, x => x.elim (ind_nonneg _).trans fun ⟨_, _, _, _, v, w⟩ => (Law.E_nonneg _ fun a => nonneg (w a)).trans v
/-- What cannot fail from g is ONE tree, sure on every log that holds g (take g empty: on every log). -/
theorem Reach.blind [Inhabited α] {P : α → Log → Prop} (m : ∀ g h, g.Le h → B g → B h) : ∀ {n g}, Reach S (fun h => B h ∨ ∃ o, P o h) n g 0 → ∃ t : Q α, t.Bare ∧
    ∀ h ms, g.Le h → t.Sure B (fun o h' ms' => ms' = ms ∧ ∃ k, P o k ∧ k.Le h') n h ms := by
  have z : ∀ {n g}, ind (¬ (B g ∨ ∃ o, P o g)) ≤ 0 → ∃ t : Q α, t.Bare ∧ ∀ h ms, g.Le h → t.Sure B (fun o h' ms' => ms' = ms ∧ ∃ k, P o k ∧ k.Le h') n h ms :=
    fun {_ g} x => ⟨.done (epsilon (P · g)), trivial, fun h _ l => (of_ind x).imp (.inr ∘ m g h l) fun y => ⟨rfl, g, epsilon_spec y, l⟩⟩
  intro n
  induction n with
  | zero => exact z
  | succ n ih =>
    rintro g (x | ⟨p, -, u, e, v, w⟩)
    · exact z x
    rw [E_eq, div_le_iff₀ (by exact_mod_cast Fintype.card_pos), zero_mul] at v
    choose t b s using fun a => ih ((w a).le le_rfl ((single_le_sum (fun b _ => (w b).nonneg) (mem_univ a)).trans v))
    refine ⟨.ask p none t, ⟨rfl, b⟩, fun h ms l => .ask fun a k x y => (List.append_nil ms).symm ▸ s a k ms fun q c r => ?_⟩
    by_cases d : p = q
    · subst d; rw [Log.put_self u] at r; exact y.trans r
    · rw [Log.put_ne d] at r; exact x q c (l q c r)
variable {β : Type} {Φ : α → Log → Prop} {n : ℕ}
section
variable (m : ∀ g h, g.Le h → B g → B h)
include m
theorem bad_run : ∀ (l : List Ans) {s : Ms α}, B s.g → B (l.foldl Ms.step s).g
  | [], _, x => x
  | a :: l, s, x => bad_run l (m _ _ (s.le a) x)
theorem Q.Sure.won : ∀ (l : List Ans) {n} {s : Ms α}, s.t.Sure B (fun o h _ => Φ o h) n s.g (s.ms.map (·.2)) → n ≤ l.length →
    B (l.foldl Ms.step s).g ∨ Won Φ (l.foldl Ms.step s) := by
  have z : ∀ l (s : Ms α), Stl (s.ms.map (·.2)) ∨ B s.g → B (List.foldl Ms.step s l).g ∨ Won Φ (List.foldl Ms.step s l) := fun l _ x =>
    x.symm.imp (bad_run m l) fun y => Won.run l (.inl y)
  intro l
  induction l with
  | nil => rintro (_ | n) ⟨_ | _, g, _⟩ x u; exacts [x.elim (z _ _) fun y => .inr (.inr ⟨_, g, rfl, y, .refl g⟩), z _ _ x, (nomatch u), (nomatch u)]
  | cons a l ih =>
    rintro n ⟨_ | ⟨p, k, t⟩, g, ms⟩ x u
    · exact (by cases n <;> exact x : _ ∨ _).elim (z _ _) fun y => .inr (Won.run _ (.inr ⟨_, g, rfl, y, .refl g⟩))
    cases n
    · exact z _ _ x
    refine x.elim (z _ _) fun w => ih ?_ (Nat.le_of_succ_le_succ u)
    rw [step_g, show (Ms.step ⟨.ask p k t, g, ms⟩ a).ms.map (·.2) = ms.map (·.2) ++ k.toList by cases k <;> simp [Ms.step, Q.hd]]
    exact w a
/-- After ANY program t that ends in x within T calls. -/
theorem sure_after {f : β → Q α} {x} (h : ∀ g ms, (f x).Sure B (fun o h _ => Φ o h) n g ms) : ∀ (l : List Ans) T (t : Q β) g ms, t.go (l.take T) g = .done x →
    T + n ≤ l.length → B (l.foldl Ms.step ⟨t.bind f, g, ms⟩).g ∨ Won Φ (l.foldl Ms.step ⟨t.bind f, g, ms⟩)
  | l, T, .done y, g, ms, e, u => by
    obtain rfl : y = x := Q.done.inj (Eq.trans (by cases l.take T <;> rfl) e)
    exact Q.Sure.won m l (s := ⟨f y, g, ms⟩) (h _ _) (by omega)
  | [], _, .ask .., _, _, e, _ => by rw [List.take_nil] at e; cases e
  | _ :: _, 0, .ask .., _, _, e, _ => nomatch e
  | _ :: l, T + 1, .ask _ _ k, _, _, e, u => sure_after h l T (k _) _ _ e (by simp at u; omega)
variable {V : Validator} {S T : ℕ}
/-- The same in the statement's words. -/
theorem play_sure {r t} {f : β → Q (Out V)} {x} {Φ : Out V → Log → Prop} (h : ∀ g ms, (f x).Sure B (fun o h _ => Φ o h) n g ms) (u : T + n ≤ S) (ω : Tape S)
    (e : Q.go ((List.ofFn ω).take T) t (fun _ => none) = .done x) : let P : Play V 0 := ⟨r, nofun, t.bind f⟩
    B (P.G ω S) ∨ (Pair (·.take 60) fun s => ∃ n, P.Marks ω n ∧ s = n.c1) ∨ ∃ o k, (P.t.go (.ofFn ω) fun _ => none) = .done o ∧ Φ o k ∧ k.Le (P.G ω S) := by
  intro P
  rw [P.G_st ω S le_rfl, Play.take_all]
  refine (sure_after m h _ T t _ [] e (by simpa)).imp_right (.imp (fun ⟨a, b, x, y, z⟩ => ?_) fun ⟨o, k, x, y⟩ => ⟨o, k, (go_step _ P.t.init).trans x, y⟩)
  have : ∀ s, (∃ n ∈ (P.st (.ofFn ω)).ms.map (·.2), s = n.c1) → ∃ n, P.Marks ω n ∧ s = n.c1 := fun s ⟨n, i, e⟩ =>
    let ⟨z, j, d⟩ := List.mem_map.1 i; ⟨n, (P.marks_iff ω _).2 ⟨z.1, d ▸ j⟩, e⟩
  exact ⟨a, b, this a x, this b y, z⟩
end
theorem Rare.play (x : Rare B ε) {V U} (P : Coin → Play V U) (T) {i : Fintype (Coin × Tape T)} : Pr (fun z : Coin × Tape T => B ((P z.1).G z.2 T)) ≤ ε T := by
  rw [Pr, mean_pair]
  exact Law.E_le _ fun r => by simp only [Play.G_eq]; exact x _ T
end ByteValidator
#print axioms ByteValidator.rare_fam
#print axioms ByteValidator.play_sure
