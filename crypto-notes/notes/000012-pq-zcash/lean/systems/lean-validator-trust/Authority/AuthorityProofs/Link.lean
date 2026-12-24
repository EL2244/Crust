import Authority.AuthorityProofs.Ghost
import Authority.AuthorityProofs.JoinInterface
/-! The link: the matrix is one of M answers drawn blind to the keys, or a guessed digest. -/
open Classical Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.GhostCalls
open TapeTheorems ByteValidator.Core Function SealLevels
variable {α β Ω : Type}
def All (φ : α → Prop) : Q α → Prop
  | .done a => φ a
  | .ask _ _ k => ∀ y, All φ (k y)
variable {φ : α → Prop}
theorem All.chain {a n} {e : Ans → Q α} (h : ∀ y, All φ (e y)) : ∀ k i f r c p d, All φ (chainQ a n e k i f r c p d)
  | 0, _, _, _, _, _, _ => h
  | k + 1, _, _, _, _, _, _ => fun _ => chain h k ..
theorem All.press {m} {V n hm z tn Y L} {q : Req m} {e : List Str → Q α} (h : ∀ y, All φ (e y)) : All φ (press V n hm z tn Y L q e) := by
  have t : ∀ a b c d t p u, All φ (three q a b c d t p u e) := fun _ _ _ _ _ _ _ => chain (fun _ => chain (fun _ => chain (fun _ => h _) ..) ..) ..
  rw [press_eq, pre]
  split
  exacts [chain (fun _ => t ..) .., fun _ _ _ _ => t ..]
theorem All.play {m} {P : Req m → (List Str → Q α) → Q α} {e : β → Q α} (h : ∀ x, All φ (e x)) (u : ∀ q e, (∀ y, All φ (e y)) → All φ (P q e)) : ∀ B : Pg m β, All φ (B.play P e)
  | .out o => h o
  | .ask _ k => fun y => play h u (k y)
  | .press q k => u q _ fun y => play h u (k y)
theorem All.run : ∀ (l : List Ans) (s : Ms α), All φ s.t → ∀ o, (l.foldl Ms.raw s).t.out = some o → φ o
  | [], ⟨.done _, _, _⟩, h, _, rfl => h
  | a :: l, ⟨.done o, g, ms⟩, h, _, e => run l (Ms.raw ⟨.done o, g, ms⟩ a) h _ e
  | a :: l, ⟨.ask p n k, g, ms⟩, h, _, e => run l (Ms.raw ⟨.ask p n k, g, ms⟩ a) (h _) _ e
theorem run_le : ∀ (l : List Ans) (s : Ms α), Le s.g (l.foldl Ms.raw s).g
  | [], _ => fun _ _ => id
  | _ :: l, s => fun _ _ h => run_le l _ _ _ (s.le _ _ _ h)
/-- Over n uniform answers, a new answer has a given label with probability at most n / 2^256. -/
theorem hit (x : Str) : ∀ n (s : Ms α), (U (Fin n → Ans)).P (fun ω => ∃ p a, s.g p = none ∧ ((List.ofFn ω).foldl Ms.raw s).g p = some a ∧ lab a = x) ≤ n / 2 ^ 256
  | 0, s => ((Law.P_mono _ fun _ ⟨_, _, a, b, _⟩ => nomatch a.symm.trans b).trans (Law.P_false _).le).trans (by simp)
  | n + 1, s => by
    refine (E_cons fun l => ind (∃ p a, s.g p = none ∧ (l.foldl Ms.raw s).g p = some a ∧ lab a = x)).trans_le ((Law.E_mono _ (g := fun a => ind (lab a = x) + n / 2 ^ 256)
      fun a => ?_).trans ?_)
    · refine le_trans (Law.P_mono _ fun ω ⟨p, y, u, v, w⟩ => or_iff_not_imp_right.2 fun o => ?_) ((Law.P_or _ _ _).trans (add_le_add (Law.E_const _ _).le (hit x n (s.raw a))))
      by_cases e : p = s.t.hd.1
      · cases (run_le _ _ _ _ (s.got _)).symm.trans (e ▸ v)
        rwa [← e, u] at w
      · exact absurd ⟨p, y, (if_neg e).trans u, v, w⟩ o
    · rw [Law.E_add, Law.E_const, Nat.cast_succ, add_div, add_comm]
      exact add_le_add_right ((P_unif _).trans_le (lab_law x)) _
variable [Fintype Ω] [Nonempty Ω] {bad : Str → Ω → Prop} {ε : ℝ} {hm : α → Str} {h : β → Str} {e : β → Ω → Q α}
def Met (g : Log) (x : Str) : Prop := ∃ p a, p[0]! = 3 ∧ g p = some a ∧ a.out 144 0 = x
theorem met_of {g ro d z a} (h : gb g 3 ro d = some z) (l : ro.length = 40) (e : g z.1 = some a) : Met g (a.out 144 0) :=
  let ⟨_, _, _, _, x, _⟩ := CallFormat.gb_abs h l; ⟨z.1, a, x ▸ rfl, e, rfl⟩
theorem tried (e0 : 0 ≤ ε) (few : (U Ans).E (fun a => (U Ω).P (bad (a.out 144 0))) ≤ ε) (all : ∀ x ξ, All (hm · = h x) (e x ξ)) : ∀ n (Z : Pg 0 β) M g ms, Z.Tries M →
    ((U Ω).E fun ξ => (U (Fin n → Ans)).P fun ω => let s := (List.ofFn ω).foldl Ms.raw ⟨Z.play (·.u.elim0) (e · ξ), g, ms⟩
      ∃ o, s.t.out = some o ∧ Met s.g (hm o) ∧ bad (hm o) ξ) ≤ (U Ω).P (fun ξ => ∃ x, Met g x ∧ bad x ξ) + M * ε + n / 2 ^ 256
  | _, .press q _, _, _, _, _ => q.u.elim0
  | n, .out x, M, g, ms, _ => by
    refine (Law.E_mono _ (g := fun ξ => ind (∃ x, Met g x ∧ bad x ξ) + n / 2 ^ 256) fun ξ => le_trans (Law.P_mono _ fun ω => ?_)
      ((Law.P_or _ _ _).trans (add_le_add (Law.E_const _ _).le (hit ((h x).take 32) n ⟨e x ξ, g, ms⟩)))).trans ?_
    · rintro ⟨o, u, ⟨p, a, c, v, w⟩, y⟩
      cases d : g p with
      | none => exact .inr ⟨p, a, d, v, All.run _ _ (all x ξ) o u ▸ w ▸ by
          simp [lab, Ans.out, List.range_succ, List.take_take, List.take_append_of_le_length, (a 0).2]⟩
      | some b => exact .inl ⟨_, ⟨p, a, c, d.trans ((run_le _ ⟨e x ξ, g, ms⟩ _ _ d).symm.trans v), w⟩, y⟩
    · rw [Law.E_add, Law.E_const]; exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  | 0, .ask p k, M, g, ms, _ => (Law.E_le _ fun ξ => (Law.P_mono _ fun _ ⟨_, u, _⟩ => nomatch u).trans (Law.P_false _).le).trans
      (add_nonneg (add_nonneg (Law.P_nonneg _ _) (by positivity)) (by positivity))
  | n + 1, .ask p k, M, g, ms, ⟨M', l, t⟩ => by
    refine (Law.E_congr _ fun ξ => E_cons fun l => ind (let s := l.foldl Ms.raw ⟨(Pg.ask p k).play (·.u.elim0) (e · ξ), g, ms⟩
      ∃ o, s.t.out = some o ∧ Met s.g (hm o) ∧ bad (hm o) ξ)).trans_le ((Law.E_comm ..).trans_le ((Law.E_mono _ fun a => (tried e0 few all n (k ((g p).getD (mix none a))) M'
      (fun x => if x = p then some ((g p).getD (mix none a)) else g x) (ms ++ []) (t _)).trans
      (add_le_add_left (add_le_add_left ((Law.P_mono _ (B := fun ξ => (∃ x, Met g x ∧ bad x ξ) ∨ p[0]! = 3 ∧ bad (a.out 144 0) ξ) ?_).trans (Law.P_or _ _ _)) _) _)).trans ?_))
    · rintro ξ ⟨_, ⟨q, y, c, u, rfl⟩, v⟩
      dsimp only at u
      split_ifs at u with w
      · subst w
        cases d : g q <;> rw [d, mix_none] at u <;> cases u
        exacts [.inr ⟨c, v⟩, .inl ⟨_, ⟨q, _, c, d, rfl⟩, v⟩]
      · exact .inl ⟨_, ⟨q, y, c, u, rfl⟩, v⟩
    · simp only [Law.E_add, Law.E_const]
      have : (U Ans).E (fun a => (U Ω).P fun ξ => p[0]! = 3 ∧ bad (a.out 144 0) ξ) + M' * ε ≤ M * ε := by
        have : ((M' + if p[0]! = 3 then 1 else 0 : ℕ) : ℝ) * ε ≤ M * ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) e0
        split_ifs at this with c <;> simp only [c, true_and, false_and, Law.P_false, Law.E_const] <;> push_cast at this <;> linarith
      have : (n : ℝ) / 2 ^ 256 ≤ (n + 1 : ℕ) / 2 ^ 256 := by gcongr; omega
      linarith
theorem out_law (E : Str → Prop) : (U Ans).P (fun a => E (a.out 144 0)) = (U (Wd 144)).P fun w => E w.1 := by
  have := Pr_slice (σ := fun t : Fin 144 => (⟨t / 64, by omega⟩, ⟨t % 64, by omega⟩)) (fun a b e => by simp only [Prod.mk.injEq, Fin.mk.injEq] at e; omega)
    (i := inferInstance) fun x => E (.ofFn x)
  rw [Law.P, Law.P, ← E_equiv (wdE 144).symm]
  refine Eq.trans (Law.E_congr _ fun a => congrArg (ind <| E ·) ?_) ((P_unif _).trans (this.trans (P_unif _).symm))
  have l := fun j => (a j).2
  rw [show a.out 144 0 = (((a 0).1 ++ ((a 1).1 ++ (a 2).1)).drop 0).take 144 from congrArg (fun x => List.take 144 (_ ++ (_ ++ x))) (List.append_nil _),
    slice_eq _ (by simp [l])]
  refine congrArg List.ofFn (funext fun t => ?_)
  obtain ⟨j, i, u, e⟩ : ∃ j i, i < 64 ∧ t.1 = 64 * j + i := ⟨_, _, Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
  have : j < 3 := by omega
  simp only [comp, byt, show t.1 / 64 = j by omega, show t.1 % 64 = i by omega, Nat.zero_add]
  refine (congrArg (fun x : ℕ => ((a 0).1 ++ ((a 1).1 ++ (a 2).1))[x]!) e).trans ?_
  interval_cases j <;> simp [List.getElem?_append, l, u, show 128 + i - 64 = 64 + i by omega, show ¬ 128 + i < 64 by omega] <;> rfl
theorem few_of (bad : Str → Ω → Prop) (h : (U (Wd 144 × Ω)).P (fun x => bad x.1.1 x.2) ≤ ε) : (U Ans).E (fun a => (U Ω).P (bad (a.out 144 0))) ≤ ε := by
  rw [Law.P, E_pair, Law.E_comm] at h
  exact (Law.E_comm ..).trans_le ((Law.E_congr _ fun ξ => out_law (bad · ξ)).trans_le h)
end ByteValidator.GhostCalls
namespace ByteValidator
open GhostCalls TapeTheorems ByteValidator.Core
theorem link_of (W : Warden) (hW : ∀ c fl r g bs R, W.run c fl r g bs = some R → Met g (W.hm fl)) : Link W := fun n X M t => by
  have := tried (Ω := Coin × World.Keys n × (Req n → Luck)) (bad := fun h ξ => Loose vk h (World.Yn 6 ξ.2.1)) (ε := n / 2 ^ 119) (hm := fun o : Out W.1 => W.hm o.files)
    (h := fun z : World.One W n => z.1) (e := fun z ξ => World.rest ξ.1 (World.Yn 6 ξ.2.1) z (World.dv 6 W ξ.2.1 ξ.2.2 z.1)) (by positivity)
    (few_of (fun h (ξ : Coin × World.Keys n × (Req n → Luck)) => Loose vk h (World.Yn 6 ξ.2.1)) (by
      rw [P_unif, show (World.Yn 6 : World.Keys n → _) = fun k u => (k u).2.2.1 ++ [0] from rfl]; simpa only [Fintype.card_fin] using loose_all (U := Fin n) vk))
    (fun z ξ => All.play (fun y => All.play (fun _ => y.2.1.2) (fun _ _ => All.press) _) (fun _ _ => All.press) _)
    X.T (.ask [] fun _ => X.Z) M (fun _ => none) [] ⟨M, le_rfl, fun _ => t⟩
  rw [E_pair, Law.E_congr _ fun r => E_pair _] at this
  rw [X.pr_eq, mul_div_assoc]
  refine (Law.E_mono _ fun r => Law.E_mono _ fun k => Law.E_mono _ fun σ => Law.P_mono _ fun ω ⟨o, R, e, l⟩ => ?_).trans (this.trans (add_le_add_left
    ((add_le_add_left ((Law.P_mono _ fun _ ⟨_, ⟨_, _, _, u, _⟩, _⟩ => nomatch u).trans (Law.P_false _).le) _).trans_eq (zero_add _)) _))
  have := (Play.ends_iff _ ω).1 e
  exact ⟨o, this.1, hW _ _ _ _ _ _ this.2, l⟩
end ByteValidator
#print axioms ByteValidator.link_of
