import Authority.AuthorityProofs.Fair
import Validator.ValidatorProofs.Lists
/-! The finder's lists; the game on whole calls. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator
/-- Listed follows from Few and Always. Its exception is a collision on 60 bytes, so the count holds in every run that the finder reads. -/
theorem listed {V : Validator} (f : Few V) (al : Always V) : Listed V := fun U T N P ω τ o R e ch h => by
  refine ⟨or_iff_not_imp_left.2 fun n => ?_, or_iff_not_imp_left.2 (ShortListsModel.wide_few f al)⟩
  obtain ⟨M, l, m⟩ := ShortListsModel.names_list o.c ch o.N
  refine (Set.encard_le_encard fun s x => ?_).trans ((Set.encard_union_le _ _).trans (add_le_add
    ((ShortListsModel.known_few f e (al _ _ _ _ _ R e.2).1.1 n fun _ => id).trans_eq (by rw [mul_comm])) ((ShortListsModel.mem_few M).trans (Nat.cast_le.2 l))))
  exact or_iff_not_imp_right.2 fun u => ⟨x.1, fun ⟨_, y, z⟩ => (m s (Option.some.inj (h.symm.trans y) ▸ z)).elim x.2 u⟩
namespace FinderCalls
open TapeTheorems ByteValidator.Core
section
variable {X A S : Type} [Fintype A] [Nonempty A] [Fintype (X → A)] {nxt : S → X} {step : S → A → S} {has : S → X → Prop}
/-- Lazy sampling. -/
theorem lazy (old : ∀ s a a', has s (nxt s) → step s a = step s a') (new : ∀ s, (∀ a, has (step s a) (nxt s)) ∨ ∀ a a', step s a = step s a')
    (keep : ∀ s a x, has s x → has (step s a) x)
    (f : S → ℝ) : ∀ n s, (U (X → A)).E (fun Φ => f ((fun s => step s (Φ (nxt s)))^[n] s)) = (U (Fin n → A)).E fun ω => f ((List.ofFn ω).foldl step s)
  | 0, s => (Law.E_const _ (f s)).trans (Law.E_const _ (f s)).symm
  | n + 1, s => by
    have k : ∀ (Φ : X → A) x a n s, has s x → (fun s => step s (Function.update Φ x a (nxt s)))^[n] s = (fun s => step s (Φ (nxt s)))^[n] s := fun Φ x a n => by
      induction n with
      | zero => exact fun _ _ => rfl
      | succ n ih =>
        intro s h
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih _ (keep _ _ _ h)]
        by_cases e : nxt s = x
        exacts [congrArg _ (old _ _ _ (e ▸ h)), by rw [Function.update_of_ne e]]
    have ih := fun a => (lazy old new keep f n (step s a)).trans (Law.E_congr (g := fun ω => f ((List.ofFn (Fin.consEquiv (fun _ => A) (a, ω))).foldl step s)) _
      fun ω => by simp [Fin.consEquiv])
    rw [← E_equiv (Fin.consEquiv fun _ => A), E_pair]
    rcases new s with new | c
    swap
    · exact (Law.E_const _ _).symm.trans (Law.E_congr _ fun a => Eq.trans (Law.E_congr _ fun Φ => by rw [Function.iterate_succ_apply, c _ a]) (ih a))
    rw [E_inv (s := fun z : (X → A) × A => (Function.update z.1 (nxt s) z.2, z.1 (nxt s))) fun z => by simp, Law.E_comm]
    refine Law.E_congr _ fun a => Eq.trans (Law.E_congr _ fun Φ => ?_) (ih a)
    dsimp only
    rw [Function.iterate_succ_apply, Function.update_self, k _ _ _ _ _ (new _)]
theorem P_inj {I J ι B : Type} [Fintype I] [Fintype J] [Fintype ι] [Fintype B] [Nonempty B] {σ : ι → I × J} (h : Function.Injective σ) {i : Fintype (I → J → B)}
    {j : Fintype (ι → B)} (E : (ι → B) → Prop) : (U (I → J → B)).P (fun Φ => E fun x => Φ (σ x).1 (σ x).2) = (U (ι → B)).P E :=
  (E_equiv (Equiv.curry I J B).symm fun Φ => ind (E (Φ ∘ σ))).trans ((P_unif _).trans ((Pr_inst _ _ _).trans ((Pr_inj h E).trans ((Pr_inst _ _ _).trans (P_unif _).symm))))
end
def w128 (p : Str) : Wd 128 := ⟨(p ++ zero 128).take 128, by simp⟩
noncomputable def spot (x : Wd 128) : Pt × Fin 512 := if h : ∃ z : Pt × Fin 512, z.2 < blocks z.1 ∧ call z.1 z.2 = x then h.choose else (x, 0)
theorem w128_eq {p : Str} (h : p.length = 128) : (w128 p).1 = p := List.take_left' h
theorem bl_len {p j} (h : j < blocks p) : p.length = 128 := not_not.1 fun n => by rw [blocks, if_pos n] at h; omega
theorem spot_spec (x) : (spot x).1.length = 128 ∧ call (spot x).1 (spot x).2 = x.1 := by
  unfold spot; split_ifs with h
  exacts [⟨bl_len h.choose_spec.1, h.choose_spec.2⟩, ⟨x.2, rfl⟩]
theorem spot_call (ap : Apart) {p} {j : Fin 512} (h : j < blocks p) : spot (w128 (call p j)) = (p, j) := by
  have e := w128_eq (p := call p j) (by unfold call; split_ifs <;> simp [bl_len h])
  have x : ∃ z : Pt × Fin 512, z.2 < blocks z.1 ∧ call z.1 z.2 = w128 (call p j) := ⟨(p, j), h, e.symm⟩
  have := ap _ _ _ _ x.choose_spec.1 h (x.choose_spec.2.trans e)
  exact (dif_pos x).trans (Prod.ext this.1 (Fin.ext this.2))
/-- Block j of p is a call of its own; answers that agree on such blocks; trees that read such blocks only and set none. -/
def Rd (p : Pt) (j : Fin 512) : Prop := j.1 < blocks p ∨ p.length = 128 ∧ j = 0 ∧ ∀ q, ∀ i < blocks q, call q i ≠ p
def Ag (p : Pt) (a a' : Ans) : Prop := ∀ j, Rd p j → a j = a' j
variable {α : Type}
def Lo : Q α → Prop
  | .done _ => True
  | .ask p n k => n.bind (·.put) = none ∧ (∀ a a', Ag p a a' → k a = k a') ∧ ∀ a, Lo (k a)
theorem Rd.len {p j} (h : Rd p j) : p.length = 128 := h.elim bl_len And.left
theorem Rd.spot (ap : Apart) {p j} : Rd p j → spot (w128 (call p j)) = (p, j)
  | .inl h => spot_call ap h
  | .inr ⟨l, e, h⟩ => by
    subst e
    exact (dif_neg fun ⟨z, x, y⟩ => h _ _ x (y.trans (w128_eq l))).trans (Prod.ext (w128_eq l) rfl)
/-- Every string of 128 bytes can be called. -/
theorem rd_all (x : Wd 128) : ∃ p j, Rd p j ∧ call p j = x.1 := by
  by_cases h : ∃ q, ∃ i < blocks q, call q i = x.1
  · obtain ⟨q, i, l, e⟩ := h
    exact ⟨q, ⟨i, l.trans_le (by unfold blocks; split_ifs <;> omega)⟩, .inl l, e⟩
  · exact ⟨x.1, 0, .inr ⟨x.2, rfl, fun q i l e => h ⟨q, i, l, e⟩⟩, rfl⟩
def Eqv (s s' : Ms α) : Prop := Lo s.t ∧ s.t = s'.t ∧ s.ms = s'.ms ∧ ∀ p j, Rd p j → (s.g p).map (· j) = (s'.g p).map (· j)
theorem Eqv.step {s s' : Ms α} {a a'} (h : Eqv s s') (x : Ag s.t.hd.1 a a') : Eqv (s.step a) (s'.step a') := by
  obtain ⟨t, g, ms⟩ := s
  obtain ⟨_, g', _⟩ := s'
  obtain ⟨l, rfl, rfl, e⟩ := h
  have y : Ag t.hd.1 ((g t.hd.1).getD a) ((g' t.hd.1).getD a') := fun j r => by
    exact (Option.getD_map (fun y : Ans => y j) _ _).symm.trans ((congrArg₂ Option.getD (e _ j r) (x j r)).trans (Option.getD_map (fun y : Ans => y j) _ _))
  refine ⟨?_, ?_, rfl, fun p j r => ?_⟩
  · cases t; exacts [trivial, l.2.2 _]
  · cases t; exacts [rfl, l.2.1 _ _ y]
  · simp only [Ms.step]
    split_ifs with u
    exacts [congrArg some (y j (u ▸ r)), e p j r]
def tot (Φ : Wd 128 → Wd 64) (p : Pt) : Ans := fun j => Φ (w128 (call p j))
theorem law (ap : Apart) (T) {i : Fintype (Wd 128 → Wd 64)} {E : Ms α → Prop} (h : ∀ s s', Eqv s s' → E s = E s') {s : Ms α} (l : Lo s.t) :
    (U (Tape T)).P (fun ω => E ((List.ofFn ω).foldl Ms.step s)) = (U (Wd 128 → Wd 64)).P fun Φ => E ((fun s => s.step (tot Φ s.t.hd.1))^[T] s) := by
  have j : Fintype (Wd 128 → Ans) := inferInstance
  have s0 : Eqv s s := ⟨l, rfl, rfl, fun _ _ _ => rfl⟩
  let st := fun (s : Ms α) (a : Ans) => s.step (if s.t.hd.1.length = 128 then a else default)
  refine Eq.trans (Law.E_congr _ fun ω => congrArg ind (h _ _ ?_).symm) ((lazy (nxt := fun s : Ms α => w128 s.t.hd.1) (step := st) (has := fun s x => s.g x.1 ≠ none)
    (fun s a a' h => ?_) (fun s => ?_) (fun s a x h => ?_) (fun s => ind (E s)) T s).symm.trans (Eq.trans (Law.E_congr _ fun Φ => congrArg ind (h _ _ ?_))
    (P_inj (i := j) (σ := fun x => (w128 (spot x).1, (spot x).2)) (fun x y e => Subtype.ext ?_) fun Φ => E ((fun s : Ms α => s.step (tot Φ s.t.hd.1))^[T] s))))
  · exact List.foldl_rel s0 fun a _ _ _ e => e.step fun j r => by rw [if_pos r.len]
  · simp only [st]
    split_ifs with u
    · rw [w128_eq u] at h
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h
      simp only [Ms.step, e, Option.getD_some]
    · rfl
  · by_cases u : s.t.hd.1.length = 128
    exacts [.inl fun a => by rw [w128_eq u, Ms.got]; nofun, .inr fun _ _ => by simp only [st, if_neg u]]
  · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h
    rw [s.le _ _ _ e]; nofun
  · induction T with
    | zero => exact s0
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ih.step fun j r => by rw [if_pos r.len, ← ih.2.1, tot, r.spot ap]
  · obtain ⟨a, b⟩ := Prod.mk.inj e
    rw [← (spot_spec x).2, ← (spot_spec y).2, b, ← w128_eq (spot_spec x).1, a, w128_eq (spot_spec y).1]
section
variable {V : Validator} {U T : ℕ} (P : Play V U)
theorem fin_eq (h : Lo P.t) (l) : P.effL l = l ∧ Lo (P.st l).t := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, h⟩
  | append_singleton l a ih =>
    rw [P.effL_snoc, ih.1, P.put_eq, P.st_snoc, Ms.put, Ms.step]
    obtain ⟨-, ih⟩ := ih
    cases e : (P.st l).t <;> rw [e] at ih
    exacts [⟨congrArg (l ++ [·]) (mix_none a), trivial⟩, ⟨congrArg (l ++ [·]) ((congrArg (mix · a) ih.1).trans (mix_none a)), ih.2.2 _⟩]
theorem on_eq (Φ) : ∀ T, let l := (fun l => l ++ [tot Φ (P.next l).1])^[T] []
    List.ofFn (P.on (T := T) Φ) = l ∧ P.st l = (fun s => s.step (tot Φ s.t.hd.1))^[T] P.t.init
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    have ih := on_eq Φ n
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', P.st_snoc, ← ih.2, ← P.next_eq, List.ofFn_succ_last]
    exact ⟨congrArg (· ++ _) ih.1, rfl⟩
theorem play_law (ap : Apart) (h : Lo P.t) {i : Fintype (Wd 128 → Wd 64)} {E : Tape T → Prop} {E' : Ms (Out V) → Prop} (e : ∀ ω, E (P.eff ω) ↔ E' (P.fin (.ofFn ω)))
    (x : ∀ s s', Eqv s s' → E' s = E' s') : (Core.U (Tape T)).P (fun ω => E (P.eff ω)) = (Core.U (Wd 128 → Wd 64)).P fun Φ => E (P.on Φ) := by
  have a : ∀ l, P.fin l = P.st l := fun l => by rw [← P.st_eff, (fin_eq P h l).1]
  have b : ∀ ω : Tape T, P.eff ω = ω := fun ω => List.ofFn_injective ((P.ofFn_eff ω).trans (fin_eq P h _).1)
  refine Eq.trans ?_ ((law ap T (i := i) x (s := P.t.init) h).trans (Law.E_congr _ fun Φ => ?_))
  · simp only [e, a]; rfl
  · beta_reduce
    rw [← b (P.on Φ), e, a, (on_eq P Φ T).1, (on_eq P Φ T).2]
end
theorem lo_chain {a n} {e : Ans → Q α} (ha : a < 32) (hn : Option.bind n (·.put) = none) (he : ∀ y, Lo (e y)) :
    ∀ k i f r (c p d : Str), f < 2 → c.length = 40 → p.length ≤ 80 → Lo (chainQ a n e k i f r c p d) := by
  have b : ∀ f r i (c p : Str), f < 2 → c.length = 40 → p.length ≤ 80 → blocks (gpt a f r i c p) = 1 ∧ blocks (gpt a (f + 2) r 0 c p) = 512 := fun f r i c p u v w => by
    have l : ∀ f i, (gpt a f r i c p).length = 128 := fun _ _ => by simp [gpt, zf, v]; omega
    have x : ∀ f i, (gpt a f r i c p)[0]! < 32 := fun _ _ => (Nat.mod_le _ _).trans_lt ha
    simp only [blocks, l, x, if_true]
    rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> exact ⟨rfl, rfl⟩
  intro k
  induction k with
  | zero => exact fun i f r c p d u v w => ⟨hn, fun _ _ x => congrArg e (funext fun j => x j (.inl (j.2.trans_eq (b f r i c p u v w).2.symm))), he⟩
  | succ k ih => exact fun i f r c p d u v w => ⟨rfl, fun _ _ x => by simp only [x 0 (.inl ((b f r i c p u v w).1 ▸ one_pos))],
      fun y => ih _ _ _ _ _ _ two_pos (by simp [(y 0).2]) (List.length_take_le ..)⟩
theorem lo_call {a ro d n} {e : Ans → Q α} (ha : a < 32 ∧ (role ro).length = 40) (hn : Option.bind n (·.put) = none) (he : ∀ y, Lo (e y)) : Lo (callQ a ro d n e) :=
  lo_chain ha.1 hn he _ _ _ _ _ _ _ one_lt_two ha.2 ((List.length_take_le ..).trans (by omega))
theorem lo_press {U D hm z tn Y L} {q : Req U} {e : List Str → Q α} (h : ∀ y, Lo (e y)) : Lo (press D 0 hm z tn Y L q e) := by
  have a : 4 < 32 ∧ (role "q a").length = 40 := by decide +kernel
  rw [press_eq, pre, if_pos rfl]
  exact lo_call (by decide +kernel) rfl fun _ => lo_call a rfl fun _ => lo_call a rfl fun _ => lo_call a rfl fun _ => h _
theorem lo_play {U β} {D : Req U → (List Str → Q α) → Q α} (d : ∀ q e, (∀ y, Lo (e y)) → Lo (D q e)) {f : β → Q α} {e} (h : ∀ b, e b → Lo (f b)) :
    ∀ B : Pg U β, B.Calls e → Lo (B.play D f)
  | .out _, x => h _ x
  | .ask _ _, ⟨⟨j, r, x⟩, y⟩ => ⟨rfl, fun a a' u => congrArg _ (x a a' (u j r)), fun a => lo_play d h _ (y a)⟩
  | .press _ _, x => d _ _ fun y => lo_play d h _ (x y)
end FinderCalls
open TapeTheorems FinderCalls in
theorem calls_of {W : Warden} (ap : Apart) (re : Reals W.1) : Calls W := fun U X h E m => by
  have lo : ∀ r k σ, Lo (X.play 0 r k σ).t := fun r k σ => ⟨rfl, fun _ _ _ => rfl, fun _ => lo_play (·.u.elim0) (fun _ x => lo_play (fun _ _ => lo_press)
    (fun _ y => lo_play (fun _ _ => lo_press) (fun _ _ => by exact trivial) _ (y r)) _ (x _)) _ h⟩
  have rn : ∀ {s s' : Ms (Out W.1)}, Eqv s s' → ∀ c fl r bs, W.run c fl r s.g bs = W.run c fl r s'.g bs := fun e c fl r bs =>
    (re c fl r bs).2 _ _ fun p j l => e.2.2.2 p j (.inl l)
  rw [mean_eq _ inferInstance]
  simp only [World.pr_eq]
  symm
  rw [Law.E_comm]
  refine Law.E_congr _ fun r => ?_
  rw [Law.E_comm]
  refine Law.E_congr _ fun k => ?_
  rw [Law.E_comm]
  refine Law.E_congr _ fun σ => (Law.E_congr _ fun Φ => Law.E_const _ (ind (E _ (Play.on _ Φ)))).trans (Eq.symm ?_)
  rcases List.mem_pair.1 m with rfl | rfl
  · exact play_law _ ap (lo r k σ) (E' := fun s => ∃ o R, (s.t.out = some o ∧ W.run o.c o.files r s.g o.bs = some R) ∧ ∀ ch ∈ parse o.c o.bs,
      o.N.Fits ∧ (ch.Sup o.c o.N.notes ∨ ch.Dbl o.c o.N.notes ∨ o.N.Dev o.c ch)) (fun ω => by simp only [Play.Broken, Play.Lost, Play.ends_iff]; rfl)
      fun _ _ e => by simp only [rn e, e.2.1]
  · exact play_law _ ap (lo r k σ) (E' := fun s => Play.ThfS r _ s.t.out s.g (s.ms.map fun z => (z.2.u, z.2.m))) (Play.thf_iff _)
      fun _ _ e => by simp only [Play.ThfS, rn e, e.2.1, e.2.2.1]
end ByteValidator
#print axioms ByteValidator.listed
#print axioms ByteValidator.calls_of
