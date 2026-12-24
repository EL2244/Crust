import SignatureFloors.JointCoinStatements
import RedrawFloors.LateRedrawForger
/-! From joint bounds to separate ones: cache each algorithm's answers and cut it off at its bound. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
section
variable {X Y M R0 R SK PK S : Type}

/-- cache the answers, stop with d after n new cells -/
def Q.cut {α : Type} (d : α) : Q X Y α → ℕ → (X → Option Y) → Q X Y α
  | .ret a, _, _ => .ret a
  | .ask x k, n, c => match c x with
    | some y => Q.cut d (k y) n c
    | none => if n = 0 then .ret d else .ask x fun y => Q.cut d (k y) (n - 1) (Function.update c x (some y))

lemma Q.cut_depth {α : Type} (d : α) : ∀ (t : Q X Y α) n c, (t.cut d n c).Depth n
  | .ret _, _, _ => trivial
  | .ask x k, n, c => by
      unfold Q.cut
      split
      · exact Q.cut_depth d _ n c
      · split_ifs with h
        · trivial
        · exact ⟨by omega, fun y => Q.cut_depth d _ _ _⟩

lemma Q.cut_run {α : Type} (d : α) (f : X → Y) : ∀ (t : Q X Y α) n (c : X → Option Y),
    (∀ x y, c x = some y → f x = y) →
    (t.cut d n c).run f = t.run f ∨ ((t.cut d n c).run f = d ∧
      n < ((t.calls f).toFinset.filter fun x => c x = none).card)
  | .ret _, _, _, _ => Or.inl rfl
  | .ask x k, n, c, hc => by
      unfold Q.cut
      split
      · rename_i y hy
        have e := hc x y hy
        subst e
        refine (Q.cut_run d f _ n c hc).imp id fun H => ⟨H.1, H.2.trans_le (card_le_card fun z hz => ?_)⟩
        simp only [mem_filter, List.mem_toFinset, Q.calls, List.mem_cons] at hz ⊢
        tauto
      · rename_i hy
        split_ifs with h
        · exact Or.inr ⟨rfl, h ▸ card_pos.2 ⟨x, by simp [Q.calls, hy]⟩⟩
        · refine (Q.cut_run d f (k (f x)) (n - 1) (Function.update c x (some (f x))) fun z y hz => ?_).imp
            id fun H => ⟨H.1, ?_⟩
          · by_cases e : z = x
            · subst e; simpa using hz
            · rw [Function.update_of_ne e] at hz; exact hc z y hz
          · have : (((k (f x)).calls f).toFinset.filter fun z => Function.update c x (some (f x)) z = none)
                ⊂ ((Q.ask x k).calls f).toFinset.filter fun z => c z = none := by
              refine (ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, by simp [Q.calls, hy], by simp⟩
              simp only [mem_filter, List.mem_toFinset, Q.calls, List.mem_cons] at hz ⊢
              by_cases e : z = x
              · subst e; simp at hz
              · rw [Function.update_of_ne e] at hz; tauto
            have := card_lt_card this
            omega

lemma Q.cut_eq {α : Type} (d : α) {f : X → Y} {t : Q X Y α} {n} (h : (t.calls f).toFinset.card ≤ n) :
    (t.cut d n fun _ => none).run f = t.run f :=
  (Q.cut_run d f t n _ (by simp)).resolve_right fun H => by
    have := H.2.trans_le (card_filter_le _ _); omega

lemma Q.cut_calls {α : Type} (d : α) (f : X → Y) : ∀ (t : Q X Y α) n (c : X → Option Y),
    (∀ x y, c x = some y → f x = y) → ((t.calls f).toFinset.filter fun x => c x = none).card ≤ n →
    ((t.cut d n c).calls f).toFinset = (t.calls f).toFinset.filter fun x => c x = none
  | .ret _, _, _, _, _ => by simp [Q.cut, Q.calls]
  | .ask x k, n, c, hc, hn => by
      unfold Q.cut
      split
      · rename_i y hy
        have e := hc x y hy
        subst e
        have e : ((Q.ask x k).calls f).toFinset.filter (fun z => c z = none)
            = ((k (f x)).calls f).toFinset.filter fun z => c z = none := by
          ext z
          simp only [mem_filter, List.mem_toFinset, Q.calls, List.mem_cons]
          refine ⟨fun ⟨a, b⟩ => ⟨a.resolve_left fun e => ?_, b⟩, fun ⟨a, b⟩ => ⟨Or.inr a, b⟩⟩
          rw [e, hy] at b; exact absurd b (by simp)
        rw [e] at hn ⊢
        exact Q.cut_calls d f _ n c hc hn
      · rename_i hy
        have e : ((Q.ask x k).calls f).toFinset.filter (fun z => c z = none) = insert x
            (((k (f x)).calls f).toFinset.filter fun z => Function.update c x (some (f x)) z = none) := by
          ext z
          simp only [mem_filter, List.mem_toFinset, Q.calls, List.mem_cons, mem_insert]
          by_cases e : z = x
          · subst e; simp [hy]
          · rw [Function.update_of_ne e]; tauto
        rw [e] at hn ⊢
        rw [card_insert_of_notMem (by simp)] at hn
        rw [if_neg (by omega)]
        simp only [Q.calls, List.toFinset_cons]
        rw [Q.cut_calls d f _ (n - 1) _ (fun z y hz => ?_) (by omega)]
        by_cases e : z = x
        · subst e; simpa using hz
        · rw [Function.update_of_ne e] at hz; exact hc z y hz

lemma Q.cut_calls_eq {α : Type} (d : α) {f : X → Y} {t : Q X Y α} {n} (h : (t.calls f).toFinset.card ≤ n) :
    ((t.cut d n fun _ => none).calls f).toFinset = (t.calls f).toFinset := by
  simpa using Q.cut_calls d f t n (fun _ => none) (by simp) ((card_filter_le _ _).trans h)

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) (f0 : X → Y) (Q0 q v : ℕ)
def cut : Scheme X Y M R0 R SK PK S where
  μ := sc.μ
  coin0 := sc.coin0
  coin := sc.coin
  Gen r := (sc.Gen r).cut ((sc.Gen r).run f0) Q0 fun _ => none
  Sign k m r := (sc.Sign k m r).cut ((sc.Sign k m r).run f0) q fun _ => none
  Ver k m s := (sc.Ver k m s).cut false v fun _ => none

lemma cut_bounds : (sc.cut f0 Q0 q v).Bounds Q0 q v :=
  ⟨fun _ => Q.cut_depth .., fun _ _ _ => Q.cut_depth .., fun _ _ _ => Q.cut_depth ..⟩

lemma cut_late (pk : PK) (ms : List M) : ∀ (a : Late X Y M S) f,
    (sc.cut f0 Q0 q v).winLate pk ms a f ≤ sc.winLate pk ms a f
  | .giveup, _ => le_rfl
  | .out m s, f => ind_mono fun H => ⟨H.1, by
      have h2 : ((sc.Ver pk m s).cut false v fun _ => none).run f = true := H.2
      rcases Q.cut_run false f (sc.Ver pk m s) v (fun _ => none) (by simp) with e | e
      · exact e ▸ h2
      · rw [e.1] at h2; exact absurd h2 (by simp)⟩
  | .query x k, f => cut_late pk ms (k (f x)) f
  | .sample _ _, _ => Law.E_mono _ fun _ => cut_late pk ms _ _
  | @Late.coin _ _ _ _ _ _ _ _, _ => Law.E_mono _ fun _ => cut_late pk ms _ _

variable {sc Q0 q v} (h : sc.Joint Q0 q v)
include h
lemma cut_sk (r f) : (sc.cut f0 Q0 q v).sk r f = sc.sk r f :=
  congrArg Prod.fst (Q.cut_eq _ (h.gen r f))
lemma cut_pk (r f) : (sc.cut f0 Q0 q v).pk r f = sc.pk r f :=
  congrArg Prod.snd (Q.cut_eq _ (h.gen r f))
lemma cut_sign (r f m r') : ((sc.cut f0 Q0 q v).Sign (sc.sk r f) m r').run f
    = (sc.Sign (sc.sk r f) m r').run f :=
  Q.cut_eq _ ((card_le_card subset_union_left).trans (h.run r f (m, r')))
lemma cut_acc (r f ρ) : (sc.cut f0 Q0 q v).Acc r f ρ f = sc.Acc r f ρ f := by
  simp only [Acc, verT, cut_sk f0 h, cut_pk f0 h, cut_sign f0 h]
  exact congrArg (· = true) (Q.cut_eq false (h.ver r f ρ))
lemma cut_early (r f pk) : ∀ (a : Early X Y M S) ms,
    (sc.cut f0 Q0 q v).winEarly (sc.sk r f) pk f a ms ≤ sc.winEarly (sc.sk r f) pk f a ms
  | .late a, ms => sc.cut_late f0 Q0 q v pk ms a f
  | .query x k, ms => cut_early r f pk (k (f x)) ms
  | .sign m k, ms => Law.E_mono _ fun r' => by
      rw [cut_sign f0 h]; exact cut_early r f pk _ _
  | @Early.coin _ _ _ _ _ _ _ _, _ => Law.E_mono _ fun _ => cut_early r f pk _ _
lemma cut_adv (A) : (sc.cut f0 Q0 q v).adv A ≤ sc.adv A :=
  Law.E_mono _ fun r => Law.E_mono _ fun f => by
    beta_reduce
    rw [cut_sk f0 h, cut_pk f0 h]; exact cut_early f0 h r f _ _ _
lemma cut_good (η) : (sc.cut f0 Q0 q v).prGoodWorld η = sc.prGoodWorld η := by
  simp only [prGoodWorld, cut_acc f0 h]; rfl
end Scheme
end
end PlainSigFloors
