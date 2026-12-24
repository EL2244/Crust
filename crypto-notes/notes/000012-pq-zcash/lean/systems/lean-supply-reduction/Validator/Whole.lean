import Validator.AddOns
import Validator.Serial
/-! The parts joined into one statement (glue). -/
open Classical
namespace ByteValidator
noncomputable section
/-- The first point that t asks and g lacks. -/
def Ask.next {α : Type} (g : Log) : Ask α → Pt
  | done _ => []
  | ask p k => (g p).elim p fun a => (k a).next g
variable (B : Caller) (g0 : List (Pt × Ans)) (t : List Str → Ask Report) (T1 : ℕ)
/-- The program of the game: T1 calls of B, which hears g0 where it is given; then the points that V (t) asks. w128 fills to 128 bytes. -/
def Caller.at (s : List (Wd 64) × Log) := spot (if s.1.length < T1 then B.ask s.1 else w128 ((t (B.blocks s.1)).next fun p => (g0.lookup p).or (s.2 p)))
def Caller.on (s : List (Wd 64) × Log) (a : Ans) : List (Wd 64) × Log := let z := B.at g0 t T1 s; let y := (s.2 z.1).getD a
  ((s.1 ++ [(g0.lookup z.1).getD y z.2]).take T1, fun p => if z.1 = p then some y else s.2 p)
def Caller.whole : Adv := let s := List.foldl (B.on g0 t T1) ([], fun _ => none); ⟨fun l => (B.at g0 t T1 (s l)).1, (B.blocks <| s · |>.1), (B.claims <| s · |>.1)⟩
/-- G is uniform on calls of 128 bytes but for the set-up's answers g0; B calls it T1 times; V runs on ALL of G and asks at most T2 points. -/
def Whole (V : Validator) : Prop := ∀ c files g0 (B : Coin → Caller) (t : Coin → List Str → Ask Report) (T1 T2 N : ℕ), 0 < N →
  (∀ z ∈ g0, SetUp z.1 ∨ z.1[0]! < 32 ∧ z.1[1]! % 2 = 0) → (∀ r g bs, V.run c files r g bs = (t r bs).run g) →
  let A := fun r => (B r).whole g0 (t r) T1; let T := T1 + T2
  Pr (fun x : Coin × (Wd 128 → Wd 64) => let G := fun y => (g0.lookup (spot y).1).elim (x.2 y) (· (spot y).2); let Φ := fun p (j : Fin 512) => G (w128 (call p j))
    let l := (B x.1).got G T1; let bs := (B x.1).blocks l; let cl := (B x.1).claims l
    (V.run c files x.1 (some ∘ Φ) bs ≠ none ∧ ((t x.1 bs).pts Φ).toFinset.card ≤ T2) ∧ ∀ ch ∈ parse c bs, (∀ o ∈ cl, o.Fits) ∧ (ch.Sup c cl ∨ ch.Dbl c cl)) ≤
  T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + T / (4 * N) + short V c files A T N + wide V c files A T N + g0.length * T / 2 ^ 256
end

/-! Proof. -/
open TapeTheorems _root_.ByteValidator.Core Finset
set_option linter.deprecated false
theorem Ask.next_new {α : Type} {Φ : Pt → Ans} {g : Log} (h : ∀ p, ∀ a ∈ g p, a = Φ p) : ∀ t : Ask α, (∃ p ∈ t.pts Φ, g p = none) → t.next g ∈ t.pts Φ ∧ g (t.next g) = none
  | .done _, ⟨_, m, _⟩ => nomatch m
  | .ask q k, ⟨p, m, e⟩ => by
    rw [next]
    cases u : g q with
    | none => exact ⟨.head _, u⟩
    | some a =>
      obtain rfl := h q a u
      exact (next_new h _ ⟨p, (List.mem_cons.1 m).resolve_left (fun x => nomatch (x ▸ e).symm.trans u), e⟩).imp_left (.tail _)
variable (B : Caller) (g0 : List (Pt × Ans)) (t : List Str → Ask Report) (T1 : ℕ)
theorem G_on {V c fl r T} (ω : Tape T) : ∀ n ≤ T, Game.G (V := V) ⟨c, fl, r, B.whole g0 t T1⟩ ω n = (((List.ofFn ω).take n).foldl (B.on g0 t T1) ([], fun _ => none)).2
  | 0, _ => rfl
  | n + 1, l => funext fun p => by
    have e : (List.ofFn ω)[n]? = some (ω ⟨n, l⟩) := by simp [show n < T from l]
    rw [Game.G, G_on ω n (by omega), List.take_succ, e, Option.toList_some, List.foldl_concat]
    show Option.or _ (if (B.at g0 t T1 (((List.ofFn ω).take n).foldl _ _)).1 = p then _ else _) = if _ then _ else _
    split_ifs with u
    · rw [u]; cases (List.foldl (B.on g0 t T1) _ _).2 p <;> rfl
    · exact Option.or_none
variable (Φ : Wd 128 → Ans)
noncomputable def Caller.run (n : ℕ) := (fun s => B.on g0 t T1 s (Φ (w128 (B.at g0 t T1 s).1)))^[n] ([], fun _ => none)
theorem run_succ (n) : B.run g0 t T1 Φ (n + 1) = B.on g0 t T1 (B.run g0 t T1 Φ n) (Φ (w128 (B.at g0 t T1 (B.run g0 t T1 Φ n)).1)) :=
  Function.iterate_succ_apply' ..
theorem run_log : ∀ n p a, ((B.run g0 t T1 Φ n).2 p).getD a = a ∨ (B.run g0 t T1 Φ n).2 p = some (Φ (w128 p))
  | 0, _, _ => .inl rfl
  | n + 1, p, a => by
    rw [run_succ]; simp only [Caller.on]
    split_ifs with u
    · exact .inr (congrArg _ (u ▸ (run_log n _ _).elim id fun e => by rw [e]; rfl))
    · exact run_log n p a
theorem got_succ (G n) : B.got G (n + 1) = B.got G n ++ [G (B.ask (B.got G n))] := Function.iterate_succ_apply' ..
theorem run_one : ∀ n, let l := B.got (fun y => (g0.lookup (spot y).1).elim (Φ (w128 (spot y).1) (spot y).2) (· (spot y).2)) (min n T1)
    (B.run g0 t T1 Φ n).1 = l ∧ l.length = min n T1
  | 0 => by rw [Nat.zero_min]; exact ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := run_one n
    rw [run_succ]; simp only [Caller.on]
    by_cases h : n < T1
    · rw [min_eq_left h.le] at a b
      rw [min_eq_left h, got_succ, (run_log B g0 t T1 Φ n _ _).elim id fun e => by rw [e]; rfl,
        Caller.at, a, if_pos (b.trans_lt h), List.take_of_length_le (by simp [b]; omega)]
      exact ⟨by cases g0.lookup _ <;> rfl, by simp [b]⟩
    · rw [min_eq_right (by omega)] at a b ⊢
      exact ⟨by rw [a, List.take_left' b], b⟩
theorem run_sub (n p) : ∀ a ∈ (g0.lookup p).or ((B.run g0 t T1 Φ n).2 p), a = (g0.lookup p).getD (Φ (w128 p)) := fun a e => by
  cases u : g0.lookup p <;> rw [u] at e
  · have e : (B.run g0 t T1 Φ n).2 p = some a := e
    exact (run_log B g0 t T1 Φ n p (Φ (w128 p))).elim (fun x => by rwa [e] at x) fun x => Option.some.inj (e.symm.trans x)
  · exact (Option.some.inj e).symm
theorem run_two (ap : Apart) {l} (e : ∀ m, (B.run g0 t T1 Φ (T1 + m)).1 = l) (n : l.length = T1) {P} (u : P = (t (B.blocks l)).pts fun p => (g0.lookup p).getD (Φ (w128 p)))
    (re : ∀ p ∈ P, 0 < blocks p) : ∀ m, #{p ∈ P.toFinset | (g0.lookup p).or ((B.run g0 t T1 Φ (T1 + m)).2 p) = none} ≤ #P.toFinset - m
  | 0 => card_filter_le _ _
  | m + 1 => by
    have ih := run_two ap e n u re m
    have s : ∀ p, (g0.lookup p).or ((B.run g0 t T1 Φ (T1 + m + 1)).2 p) = none → (B.at g0 t T1 (B.run g0 t T1 Φ (T1 + m))).1 ≠ p ∧
        (g0.lookup p).or ((B.run g0 t T1 Φ (T1 + m)).2 p) = none := fun p => by
      rw [run_succ]; simp only [Caller.on]
      split_ifs with v
      exacts [by simp, fun x => ⟨v, x⟩]
    by_cases z : ∃ p ∈ P, (g0.lookup p).or ((B.run g0 t T1 Φ (T1 + m)).2 p) = none
    · obtain ⟨x, y⟩ := Ask.next_new (run_sub B g0 t T1 Φ (T1 + m)) _ (u ▸ z)
      rw [← u] at x
      rw [Caller.at, e, if_neg n.not_lt, show spot (w128 (Ask.next _ _)) = _ from spot_call ap (j := 0) (re _ x)] at s
      refine (card_le_card (t := erase {p ∈ P.toFinset | (g0.lookup p).or ((B.run g0 t T1 Φ (T1 + m)).2 p) = none} _) fun p k =>
        mem_erase.2 ⟨(s p (mem_filter.1 k).2).1.symm, mem_filter.2 ((mem_filter.1 k).imp_right fun w => (s p w).2)⟩).trans ?_
      rw [card_erase_of_mem (mem_filter.2 ⟨List.mem_toFinset.2 x, y⟩)]; omega
    · exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun p k w => z ⟨p, List.mem_toFinset.1 k, (s p w).2⟩)).trans_le (Nat.zero_le _)
theorem whole_of {V : Validator} (su : Supply V) (re : Reals V) (gi : Given V) : Whole V := fun c fl g0 B t T1 T2 N n0 h ht => by
  refine le_trans ?_ (add_le_add (su.2.2.2.2 c fl _ (T1 + T2) N n0).2 (gi c fl g0 (fun r => (B r).whole g0 (t r) T1) (T1 + T2) N h))
  refine le_trans ?_ (Pr_or fun _ => id)
  rw [Pr, Pr, mean_pair, mean_pair]
  refine Law.E_mono _ fun r => ?_
  have j : Fintype (Wd 128 → Ans) := inferInstance
  let E := fun s : List (Wd 64) × Log => V.run c fl r (fun p => (g0.lookup p).or (s.2 p)) ((B r).blocks s.1) ≠ none ∧ ∀ ch ∈ parse c ((B r).blocks s.1),
    (∀ o ∈ (B r).claims s.1, o.Fits) ∧ (ch.Sup c ((B r).claims s.1) ∨ ch.Dbl c ((B r).claims s.1))
  refine (P_inj (i := j) (σ := fun x => (w128 (spot x).1, (spot x).2)) (fun x y e => Subtype.ext ?_) _).symm.trans_le ((Law.P_mono _ (B := fun Φ =>
    E ((B r).run g0 (t r) T1 Φ (T1 + T2))) fun Φ x => ?_).trans ((lazy (nxt := fun s => w128 ((B r).at g0 (t r) T1 s).1) (step := (B r).on g0 (t r) T1)
      (has := fun s x => s.2 x.1 ≠ none) (fun s a a' h => ?_) (fun s a => ?_) (fun s a x h => ?_) (fun s => ind (E s)) _ _).trans_le ?_))
  · obtain ⟨a, b⟩ := Prod.mk.inj e
    rw [← (spot_spec x).2, ← (spot_spec y).2, b, ← w128_eq (spot_spec x).1, a, w128_eq (spot_spec y).1]
  · have one := fun m => Nat.min_eq_right (Nat.le_add_right T1 m) ▸ run_one (B r) g0 (t r) T1 Φ (T1 + m)
    obtain ⟨⟨x1, x2⟩, x3⟩ := x
    dsimp only [E] at one x1 x2 x3 ⊢
    rw [(one _).1]
    refine ⟨?_, x3⟩
    generalize Caller.got _ _ T1 = l at one x1 x2
    generalize hΨ : (fun p (j : Fin 512) => Option.elim _ _ _) = Ψ at x1 x2
    let Ω := fun p => (g0.lookup p).getD (Φ (w128 p))
    let g' : Log := fun p => if p ∈ (t r ((B r).blocks l)).pts Ψ ∧ 0 < blocks p then some (Ω p) else none
    have s : ∀ p, ∀ a ∈ g' p, a = Ω p := fun p a e => (Option.some.inj (Option.ite_none_right_eq_some.1 e).2).symm
    rw [ht, ← Ask.enough Ψ (fun p => if p ∈ (t r ((B r).blocks l)).pts Ψ then some (Ψ p) else none) _ fun p m => if_pos m, ← ht,
      re _ _ _ _ g' _ fun p j _ u => by
        simp only [g', show 0 < blocks p by omega, and_true]
        split_ifs
        · simp only [← hΨ, Option.map_some, spot_call su.1 u, Ω]; cases g0.lookup p <;> rfl
        · rfl, ht] at x1
    have k := fun p m => of_not_not (mt (if_neg (t := some (Ω p)) (e := none)) (Ask.needs Ω g' s _ x1 p m))
    have z := (run_two (B r) g0 (t r) T1 Φ su.1 (fun m => (one m).1) (one 0).2 rfl (fun p m => (k p m).2) T2).trans_eq (Nat.sub_eq_zero_of_le
      ((card_le_card fun p m => List.mem_toFinset.2 (k p (List.mem_toFinset.1 m)).1).trans x2))
    rw [ht, Ask.enough Ω _ _ fun p m => ?_, ← Ask.enough Ω g' _ fun p m => if_pos (k p m)]
    · exact x1
    obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 (filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 z)) (List.mem_toFinset.2 m))
    exact e.trans (congrArg _ (run_sub _ _ _ _ _ _ p a e))
  · rw [w128_eq (p := (Caller.at ..).1) (spot_spec _).1] at h
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h
    simp only [Caller.on, e, Option.getD_some]
  · rw [w128_eq (p := (Caller.at ..).1) (spot_spec _).1]; simp [Caller.on]
  · simp only [Caller.on]; split_ifs; exacts [nofun, h]
  · rw [E_pair]
    refine Law.E_mono _ fun ω => (Law.E_const _ _).symm.trans_le (Law.E_mono _ fun τ => ind_mono fun x => or_iff_not_imp_right.2 fun y => ⟨?_, x.2⟩)
    rw [← not_not.1 y, G_on _ _ _ _ _ _ le_rfl, List.take_of_length_le (by simp)]
    exact x.1
theorem whole : Whole theV := whole_of supply.1 extra.1 extra.2.1
end ByteValidator
#print axioms ByteValidator.whole
