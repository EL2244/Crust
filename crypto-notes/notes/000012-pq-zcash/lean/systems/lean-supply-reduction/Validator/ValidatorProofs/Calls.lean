import Validator.ReadsAndCalls
import Validator.ValidatorProofs.Join
/-! A uniform G on whole calls gives the game of the statement. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems ByteValidator.Core
section
variable {X A S : Type} [Fintype A] [Nonempty A] [Fintype (X → A)] {nxt : S → X} {step : S → A → S} {has : S → X → Prop}
/-- Lazy sampling. -/
theorem lazy (old : ∀ s a a', has s (nxt s) → step s a = step s a') (new : ∀ s a, has (step s a) (nxt s)) (keep : ∀ s a x, has s x → has (step s a) x)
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
    rw [E_inv (s := fun z : (X → A) × A => (Function.update z.1 (nxt s) z.2, z.1 (nxt s))) fun z => by simp, Law.E_comm,
      ← E_equiv (Fin.consEquiv fun _ => A), E_pair]
    refine Law.E_congr _ fun a => Eq.trans (Law.E_congr _ fun Φ => ?_) ((lazy old new keep f n (step s a)).trans (Law.E_congr _ fun ω => by simp [Fin.consEquiv]))
    dsimp only
    rw [Function.iterate_succ_apply, Function.update_self, k _ _ _ _ _ (new _ _)]
theorem P_inj {I J ι B : Type} [Fintype I] [Fintype J] [Fintype ι] [Fintype B] [Nonempty B] {σ : ι → I × J} (h : Function.Injective σ) {i : Fintype (I → J → B)}
    {j : Fintype (ι → B)} (E : (ι → B) → Prop) : (U (I → J → B)).P (fun Φ => E fun x => Φ (σ x).1 (σ x).2) = (U (ι → B)).P E :=
  (E_equiv (Equiv.curry I J B).symm fun Φ => ind (E (Φ ∘ σ))).trans ((P_unif _).trans ((Pr_inst _ _ _).trans ((Pr_inj h E).trans ((Pr_inst _ _ _).trans (P_unif _).symm))))
end
def w128 (p : Str) : Wd 128 := ⟨(p ++ zero 128).take 128, by simp⟩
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
variable (B : Caller)
noncomputable def Caller.step (s : List (Wd 64) × Log) (a : Ans) : List (Wd 64) × Log := let z := spot (B.ask s.1); let y := (s.2 z.1).getD a
  (s.1 ++ [y z.2], fun p => if z.1 = p then some y else s.2 p)
theorem G_hear {V c fl r T} (ω : Tape T) : ∀ n ≤ T, Game.G (V := V) ⟨c, fl, r, B.adv⟩ ω n = (B.hear ((List.ofFn ω).take n)).2
  | 0, _ => rfl
  | n + 1, l => funext fun p => by
    have e : (List.ofFn ω)[n]? = some (ω ⟨n, l⟩) := by simp [show n < T from l]
    rw [Game.G, G_hear ω n (by omega), List.take_succ, e, Option.toList_some, show B.hear (_ ++ _) = B.step (B.hear _) (ω ⟨n, l⟩) from List.foldl_concat ..]
    show Option.or _ (if (spot (B.ask (B.hear ((List.ofFn ω).take n)).1)).1 = p then _ else _) = if _ then _ else _
    split_ifs with u
    · rw [u]; cases (B.hear _).2 p <;> rfl
    · exact Option.or_none
theorem tot (Φ : Wd 128 → Ans) (n) : let G := fun x => Φ (w128 (spot x).1) (spot x).2
    (fun s => B.step s (Φ (w128 (spot (B.ask s.1)).1)))^[n] ([], fun _ => none) =
      (B.got G n, fun p => if ∃ m < n, (spot (B.ask (B.got G m))).1 = p then some (Φ (w128 p)) else none) := by
  intro G
  induction n with
  | zero => exact Prod.ext rfl (funext fun _ => by simp)
  | succ n ih =>
    have y : ∀ (c : Prop) [Decidable c] (a : Ans), (if c then some a else none).getD a = a := fun _ _ _ => by split <;> rfl
    rw [Function.iterate_succ_apply', ih]
    simp only [Caller.step, y]
    refine Prod.ext (Function.iterate_succ_apply' (fun l => l ++ [G (B.ask l)]) n []).symm (funext fun p => ?_)
    simp only [Nat.exists_lt_succ_right]
    by_cases u : (spot (B.ask (B.got G n))).1 = p
    · rw [if_pos u, if_pos (.inr u), u]
    · rw [if_neg u]; exact if_congr (or_iff_left u).symm rfl rfl
theorem hear_law (ap : Apart) (T) {i : Fintype (Wd 128 → Wd 64)} {E : List (Wd 64) × Log → Prop}
    (h : ∀ l (g g' : Log), (∀ p (j : Fin 512), j < blocks p → (g p).map (· j) = (g' p).map (· j)) → E (l, g) = E (l, g')) :
    (U (Tape T)).P (fun ω => E (B.hear (.ofFn ω))) = (U (Wd 128 → Wd 64)).P fun G => E (B.got G T, B.log G T) := by
  have j : Fintype (Wd 128 → Ans) := inferInstance
  refine (lazy (nxt := fun s => w128 (spot (B.ask s.1)).1) (step := B.step) (has := fun s x => s.2 x.1 ≠ none) (fun s a a' h => ?_) (fun s a => ?_)
    (fun s a x h => ?_) (fun s => ind (E s)) T _).symm.trans (Eq.trans (Law.E_congr _ fun Φ => ?_) (P_inj (i := j) (σ := fun x => (w128 (spot x).1, (spot x).2))
      (fun x y e => Subtype.ext ?_) fun G => E (B.got G T, B.log G T)))
  · rw [w128_eq (spot_spec _).1] at h
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h
    simp only [Caller.step, e, Option.getD_some]
  · simp [Caller.step, w128_eq (spot_spec _).1]
  · simp only [Caller.step]; split_ifs; exacts [nofun, h]
  · rw [tot]
    refine congrArg ind (h _ _ _ fun p j l => ?_)
    simp only [Caller.log]
    split_ifs
    exacts [congrArg (fun z : Pt × Fin 512 => some (Φ (w128 z.1) z.2)) (spot_call ap l).symm, rfl]
  · obtain ⟨a, b⟩ := Prod.mk.inj e
    rw [← (spot_spec x).2, ← (spot_spec y).2, b, ← w128_eq (spot_spec x).1, a, w128_eq (spot_spec y).1]
theorem mean_pair {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (i) (f : α × β → ℝ) : @mean _ i f = (U α).E fun a => (U β).E fun b => f (a, b) :=
  (mean_eq i _ f).trans (E_pair f)
theorem calls {V : Validator} (ap : Apart) (re : Reals V) : Calls V := fun c fl B T N => by
  rw [broken, chance, Pr, Pr, mean_pair, mean_pair]
  refine Law.E_congr _ fun r => Eq.trans ?_ (hear_law (B r) ap T (E := fun s => V.run c fl r s.2 ((B r).blocks s.1) ≠ none ∧ ∀ ch ∈ parse c ((B r).blocks s.1),
    (∀ o ∈ (B r).claims s.1, o.Fits) ∧ (ch.Sup c ((B r).claims s.1) ∨ ch.Dbl c ((B r).claims s.1))) fun l g g' h => by rw [re _ _ _ g g' _ fun p j _ => h p j])
  rw [E_pair]
  refine Law.E_congr _ fun ω => (Law.E_const _ (ind (Game.Broken ⟨c, fl, r, (B r).adv⟩ ω))).trans ?_
  rw [Game.Broken, Game.report, G_hear _ _ _ le_rfl, List.take_of_length_le (by simp)]; rfl
end ByteValidator
#print axioms ByteValidator.calls
