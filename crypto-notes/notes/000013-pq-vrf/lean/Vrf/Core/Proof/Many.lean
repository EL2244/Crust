import Vrf.Core.Proof.Logs
import Vrf.Core.Proof.Lifts
/-! # From one user to many -/
noncomputable section
namespace Vrf.Core.Proof
namespace Many
open Classical Common Vrf.Core.System Vrf.Core.Scheme Finset
open scoped ENNReal
variable {Q α β σ : Type} {R : Q → Type} {S : Scheme Q R} {U : S.Users} (j : Fin U.n)

/-! ## What user `j` sees of a history -/
def projA : S.Act U.n × Bool → Option (S.Act 1 × Bool)
  | (.prove i x a, b) => if i = j then some (.prove 0 x a, b) else none
  | (.corrupt i, b) => if i = j then some (.corrupt 0, b) else none
def projL : (c : (S.system U).Ask) × (S.system U).Reply c → Option ((c : (S.system (alone U)).Ask) × (S.system (alone U)).Reply c)
  | ⟨.output e, r⟩ => if e.1 = j then some ⟨.output (0, e.2), r⟩ else none
  | ⟨.act (.prove i x a), r⟩ => if i = j then some ⟨.act (.prove 0 x a), r⟩ else none
  | ⟨.act (.corrupt i), r⟩ => if i = j then some ⟨.act (.corrupt 0), r⟩ else none
  | ⟨.peek p, _⟩ => p.elim
def proj (l : (S.system U).Log) : (S.system (alone U)).Log := l.filterMap (projL j)
theorem acts_proj (l : (S.system U).Log) : acts (proj j l) = (acts l).filterMap (projA j) := by
  simp only [acts, proj, List.filterMap_filterMap]
  congr 1; funext c
  rcases c with ⟨e | (⟨i, x, a⟩ | i) | p, r⟩
  exacts [by simp only [projL]; split <;> rfl, by by_cases h : i = j <;> simp only [projL, projA, h, if_true, if_false, Option.bind_some, Option.bind_none],
    by by_cases h : i = j <;> simp only [projL, projA, h, if_true, if_false, Option.bind_some, Option.bind_none], p.elim]
theorem projA_prove {c x a b} (h : projA j c = some (.prove 0 x a, b)) : c = (.prove j x a, b) := by
  rcases c with ⟨⟨i, _, _⟩ | i, _⟩ <;> simp only [projA] at h <;> split at h <;> cases h
  simp [*]
theorem projA_corrupt {c b} (h : projA j c = some (.corrupt 0, b)) : c = (.corrupt j, b) := by
  rcases c with ⟨⟨i, _, _⟩ | i, _⟩ <;> simp only [projA] at h <;> split at h <;> cases h
  simp [*]
theorem mem_prove {m : List (S.Act U.n × Bool)} {x a b} : (.prove 0 x a, b) ∈ m.filterMap (projA j) ↔ (.prove j x a, b) ∈ m :=
  List.mem_filterMap.trans ⟨fun ⟨_, h, e⟩ => projA_prove j e ▸ h, fun h => ⟨_, h, if_pos rfl⟩⟩
theorem opened_proj {m : List (S.Act U.n × Bool)} {x} (h : Opened (S := S.system (alone U)) (m.filterMap (projA j)) (0, x)) :
    Opened (S := S.system U) m (j, x) := by
  obtain ⟨l, s, o⟩ := h
  obtain ⟨m', s', rfl⟩ := List.suffix_filterMap_iff.1 s
  refine ⟨m', s', o.imp (fun ⟨l', t, h⟩ => ?_) fun ⟨y, a, h, e⟩ => ⟨y, a, (mem_prove j).1 h, e⟩⟩
  obtain ⟨m'', t', e⟩ := List.suffix_filterMap_iff.1 t
  obtain ⟨l₁, c, l₂, rfl, -, e₁, rfl⟩ := List.filterMap_eq_cons_iff.1 e.symm
  obtain rfl := projA_corrupt j e₁
  exact ⟨l₂, (List.suffix_append _ _).trans t', by simpa only [mem_prove] using h⟩
theorem fresh_proj {l : (S.system U).Log} {x} (h : Fresh l (j, x)) : Fresh (proj j l) (0, x) := by
  refine ⟨fun o => h.1 (opened_proj j (acts_proj j l ▸ o)), fun r m => ?_⟩
  obtain ⟨⟨e | (⟨i, y, a⟩ | i) | p, r'⟩, m, e'⟩ := List.mem_filterMap.1 m
  · simp only [projL] at e'; split at e' <;> cases e'
    exact h.2 r' (by rwa [← ‹e.1 = j›])
  · simp only [projL] at e'; split at e' <;> cases e'
  · simp only [projL] at e'; split at e' <;> cases e'
  · exact p.elim
theorem proof_proj {l : (S.system U).Log} {x a r} (m : ⟨.act (.prove 0 x a), r⟩ ∈ proj j l) : ⟨.act (.prove j x a), r⟩ ∈ l := by
  obtain ⟨⟨e | (⟨i, y, a⟩ | i) | p, r'⟩, m, e'⟩ := List.mem_filterMap.1 m
  · simp only [projL] at e'; split at e' <;> cases e'
  · simp only [projL] at e'; split at e' <;> cases e'
    rwa [← ‹i = j›]
  · simp only [projL] at e'; split at e' <;> cases e'
  · exact p.elim

/-! ## The reduction below the game of one user -/
def junked (κ : S.SK × S.SK) (s : (S.system U).State) : (S.system U).State := (s.1, Function.update s.2.1 j κ, s.2.2)
def solo (s : (S.system U).State) : (S.system (alone U)).State := (fun _ => s.1 j, fun _ => s.2.1 j, proj j s.2.2)
theorem serve_left {Q' G : Type} {R' : Q' → Type} {RG : G → Type} {h : (x : Q ⊕ Q') → σ → Prog G RG (Two R R' x × σ)}
    {f : (x : Q) → Prog G RG (R x)} (e : ∀ x s, h (.inl x) s = (·, s) <$> f x) (p : Prog Q R α) (s : σ) :
    (left p).serve h s = (·, s) <$> p.via f := by
  simp only [left, serve_via, serve_call, e, serve_still]
theorem stands_eq (κ x s) : (fun r => (r.1, junked j κ r.2, solo j r.2)) <$> (S.system U).host x s =
    nest (stands U j) (S.system (alone U)).host x (junked j κ s, solo j s) := by
  have sl {α : Type} (p : Prog Q R α) (t) : (left p).serve (S.system (alone U)).host t = (·, t) <$> p :=
    (serve_left (f := call) (fun _ _ => rfl) p t).trans (by rw [via_self])
  rcases x with x | e | (⟨i, x, a⟩ | i) | p
  · rfl
  · obtain ⟨i, x⟩ := e
    by_cases h : i = j
    · subst h
      simp only [nest, stands, if_true, serve_map, serve_call, host, Functor.map_map, junked, solo, proj, List.filterMap_cons, projL, id]
    · simp only [nest, stands, if_neg h, sl, host, Functor.map_map, junked, solo, proj, List.filterMap_cons, projL,
        Function.update_of_ne h]
  · by_cases h : i = j
    · subst h
      simp only [nest, stands, if_true, serve_map, serve_call, host, Functor.map_map, junked, solo, proj, List.filterMap_cons, projL, id,
        Function.update_idem, Function.update_self]
      congr 1; funext r; congr 4; funext z; rw [Subsingleton.elim z 0, Function.update_self]
    · simp only [nest, stands, if_neg h, sl, host, Functor.map_map, junked, solo, proj, List.filterMap_cons, projL,
        Function.update_of_ne h, Function.update_of_ne (Ne.symm h), Function.update_comm h]
  · by_cases h : i = j
    · subst h
      simp only [nest, stands, if_true, serve_map, serve_call, host, Functor.map_map, junked, solo, proj, List.filterMap_cons, projL, id,
        map_pure]
    · simp only [nest, stands, if_neg h, sl, host, Functor.map_map, junked, solo, proj, List.filterMap_cons, projL,
        Function.update_of_ne h, map_pure]
  · exact p.elim
theorem seat_law (g : (x : Q) → R x) (F : (Fin U.n → S.PK) × (Fin U.n → S.SK × S.SK) → Prog Q R β) :
    fixed g ((S.system (alone U)).start >>= fun y => (S.system U).start >>= fun z =>
      F (Function.update z.1 j (y.1 0), Function.update z.2 j (y.2 0))) = fixed g ((S.system U).start >>= F) := ext_mean fun φ => by
  simp only [Hop.fixed_bind, Hop.fixed_map, Common.LowBits.fixed_each, mean_bind, mean_map]
  rw [mean_each_update _ j, mean_each_update _ (0 : Fin 1)]
  refine congrArg _ (funext fun k => ?_)
  simp only [Function.update_self, mean_const]
  refine congrArg _ (funext fun v => ?_)
  congr 4 <;> funext i <;> by_cases h : i = j <;> simp [h]
theorem seated (y : (Fin 1 → S.PK) × (Fin 1 → S.SK × S.SK)) (z : (Fin U.n → S.PK) × (Fin U.n → S.SK × S.SK)) :
    let s : (S.system U).State := (Function.update z.1 j (y.1 0), Function.update z.2 j (y.2 0), [])
    junked j (z.2 j) s = (s.1, z.2, []) ∧ solo j s = (y.1, y.2, []) := by
  refine ⟨by simp [junked], ?_⟩
  simp only [solo, Function.update_self]
  exact Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]) (Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]) rfl)
def play (A : (S.system U).Player α) : Prog Q R (α × (S.system U).State) :=
  (S.system U).start >>= fun y => (A y.1).serve (S.system U).host (y.1, y.2, [])
theorem embeds_law (g) (f : α → β) (win : (S.system (alone U)).Goal β) (A) :
    fixed g (((S.system (alone U)).game win).run ((embeds U j f).run A) ()) = fixed g (play A >>= fun r => win (f r.1) (solo j r.2)) := by
  rw [play, LawfulMonad.bind_assoc, ← seat_law j, run_run]
  congr 1
  refine (bind_map_left _ _ _).trans (bind_congr fun y => ?_)
  erw [serve_left (f := call) (fun _ _ => rfl), via_self, seat, Functor.map_map, bind_map_left]
  refine bind_congr fun z => .trans ?_ (abs_bind (fun s => (junked j (z.2 j) s, solo j s)) _ _ (stands_eq j _) _ _
    fun r => win (f r.1) r.2.2)
  rw [(seated j y z).1, (seated j y z).2]; rfl
theorem chance_le {E : Env Q R} (hE : Quantum.Tabled E fun _ => true) (win : (S.system U).Goal α) (f : Fin U.n → α → β)
    (win' : (S.system (alone U)).Goal β) (h : ∀ g a s, fixed g (win a s) True ≤ ∑ j, fixed g (win' (f j a) (solo j s)) True) (A) :
    (S.system U).chance E win A ≤ ∑ j, (S.system (alone U)).chance E win' ((embeds U j (f j)).run A) := by
  refine pr_le_sum hE _ _ fun g => ?_
  have e : ((S.system U).game win).run A () = play (U := U) A >>= fun r : α × (S.system U).State => win r.1 r.2 := by
    rw [play, LawfulMonad.bind_assoc]; exact bind_map_left _ _ _
  rw [e, sum_congr rfl fun j _ => congrArg (· True) (embeds_law j g (f j) win' A)]
  simp only [Hop.fixed_bind, ← mean_ind_true, mean_bind, ← mean_sum]
  refine mean_mono _ fun r _ => ?_
  simpa only [mean_ind_true] using h g r.1 r.2
theorem fixed_anyOf (g : (x : Q) → R x) (a : α) (l) (f : α → Prog Q R Prop) : fixed g (anyOf (a :: l) f) True =
    mean (fixed g (f a)) fun u => ind u + ind (¬ u) * fixed g (anyOf l f) True := by
  show fixed g (f a >>= fun u => anyOf l f >>= fun w => pure (u ∨ w)) True = _
  simp only [Hop.fixed_bind, Hop.fixed_pure, ← mean_ind_true, mean_bind, mean_pure]
  refine congrArg _ (funext fun u => ?_)
  by_cases h : u <;> simp [h]
theorem guesses_le (g : (x : Q) → R x) (s : (S.system U).State) (l : List ((Fin U.n × S.In) × S.Out)) :
    fixed g (anyOf l fun c => (fun y => Fresh s.2.2 c.1 ∧ y = some c.2) <$> (S.system U).output s.1 c.1 s.2.1) True ≤
    ∑ j, fixed g (anyOf (l.filterMap fun c => if c.1.1 = j then some (((0, c.1.2), c.2) : (Fin 1 × S.In) × S.Out) else none)
      fun c => (fun y => Fresh (solo j s).2.2 c.1 ∧ y = some c.2) <$> (S.system (alone U)).output (solo j s).1 c.1 (solo j s).2.1) True := by
  induction l with
  | nil => simp [anyOf, Hop.fixed_pure]
  | cons c l ih =>
    obtain ⟨⟨i, x⟩, y⟩ := c
    rw [← add_sum_erase _ _ (mem_univ i)] at ih ⊢
    have e (j) (hj : j ∈ univ.erase i) : (((i, x), y) :: l).filterMap (fun c => if c.1.1 = j then
        some (((0, c.1.2), c.2) : (Fin 1 × S.In) × S.Out) else none) = l.filterMap _ :=
      List.filterMap_cons_none (if_neg (ne_of_mem_erase hj).symm)
    rw [sum_congr rfl fun j hj => by rw [e j hj], List.filterMap_cons_some (b := ((0, x), y)) (by simp), fixed_anyOf, fixed_anyOf]
    have b1 := PMF.coe_le_one (fixed g (anyOf l fun c => (fun y => Fresh s.2.2 c.1 ∧ y = some c.2) <$> (S.system U).output s.1 c.1 s.2.1)) True
    generalize (Finset.sum (univ.erase i) _ : ℝ≥0∞) = rest at *
    generalize fixed g (anyOf (List.filterMap _ l) _) True = a at *
    generalize fixed g (anyOf l _) True = b at *
    simp only [Hop.fixed_map, mean_map, ← mean_add_const]
    refine mean_mono _ fun v _ => ?_
    by_cases w' : Fresh (solo i s).2.2 (0, x) ∧ v = some y
    · rw [ind_pos w']
      refine le_trans ?_ (le_self_add.trans le_self_add)
      by_cases w : Fresh s.2.2 (i, x) ∧ v = some y
      · rw [ind_pos w, ind_neg (not_not.2 w), zero_mul, add_zero]
      · rwa [ind_neg w, ind_pos w, one_mul, zero_add]
    · have w : ¬ (Fresh s.2.2 (i, x) ∧ v = some y) := fun w => w' ⟨fresh_proj i w.1, w.2⟩
      rwa [ind_neg w, ind_pos w, one_mul, zero_add, ind_neg w', ind_pos w', one_mul, zero_add]

/-! ## Hybrids -/
variable (μ : Fin U.n × S.In → PMF S.Out)
/-- Users from `k` on give true outputs. -/
def mixed (k : ℕ) (c : Q ⊕ (S.system U).Ask ⊕ (S.system U).Entry) :=
  (S.system U).tested μ (c.elim (fun _ => true) fun c => c.elim (fun _ => true) fun e => k ≤ e.1.1) c
def world (k : ℕ) (A : (S.system U).Tester) : Prog Q R Prop := (S.system U).start >>= fun y =>
  (A y.1).serve (mixed μ k) ((y.1, y.2, []), ∅, fun _ => none) >>= fun r => pure (r.1 ∧ ∀ e ∈ r.2.2.1, Fresh r.2.1.2.2 e)
theorem world_end (A) (k b) (h : ∀ i : Fin U.n, decide (k ≤ i.1) = b) : ((S.system U).test μ b).run A () = world μ k A := by
  refine (bind_map_left _ _ _).trans (bind_congr fun y => congrArg (fun h => (A y.1).serve h _ >>= _) (funext fun c => ?_))
  rcases c with _ | _ | e
  exacts [rfl, rfl, congrArg ((S.system U).tested μ · (.inr (.inr e))) (h e.1).symm]
def split (κ : S.SK × S.SK) (s : (S.system U).State × (S.system U).Drawn) :
    ((S.system U).State × (S.system U).Drawn) × (S.system (alone U)).State × (S.system (alone U)).Drawn :=
  ((junked j κ s.1, s.2.1, fun e => if e.1 = j then none else s.2.2 e), solo j s.1, {e | (j, e.2) ∈ s.2.1}, fun e => s.2.2 (j, e.2))
def hh : (x : Q ⊕ (S.system U).Ask ⊕ (S.system U).Entry) → (S.system U).State × (S.system U).Drawn →
    Prog _ (S.system (alone U)).Tests ((S.system U).Tests x × (S.system U).State × (S.system U).Drawn) := (hybrid U j μ).host
def lift : (x : Q ⊕ (S.system (alone U)).Ask) → Prog _ (S.system (alone U)).Tests (Two R (S.system (alone U)).Reply x)
  | .inl x => call (R := (S.system (alone U)).Tests) (.inl x) | .inr c => call (R := (S.system (alone U)).Tests) (.inr (.inl c))
theorem hh_ask (c s) : hh j μ (.inr (.inl c)) s = (fun r => (r.1, r.2, s.2)) <$> (stands U j (.inr c) s.1).via lift := rfl
theorem hh_test (e s) : hh j μ (.inr (.inr e)) s = if e.1 = j then
    (fun y => (y, s.1, insert e s.2.1, s.2.2)) <$> call (R := (S.system (alone U)).Tests) (.inr (.inr (0, e.2)))
    else left ((S.system U).tested μ (j < e.1) (.inr (.inr e)) s) := rfl
theorem serve_lift (ν b) (p : Prog _ (Two R (S.system (alone U)).Reply) α) (t) :
    (p.via lift).serve ((S.system (alone U)).tested ν b) t = (fun r => (r.1, r.2, t.2)) <$> p.serve (S.system (alone U)).host t.1 := by
  rw [serve_via]
  refine (serve_abs (·, t.2) (fun x s => ?_) p t.1).symm
  cases x
  exacts [rfl, (serve_call ((S.system (alone U)).tested ν b) (.inr (.inl _)) (s, t.2)).symm]
theorem hybrid_eq (b : Bool) (κ x s) : (fun r => (r.1, split j κ r.2)) <$> mixed μ (if b then j else j + 1) x s =
    nest (hh j μ) ((S.system (alone U)).tested (fun e => μ (j, e.2)) b) x (split j κ s) := by
  rcases x with x | c | ⟨i, x⟩
  · rfl
  · have := congrArg (Functor.map fun r => (r.1, (r.2.1, (split j κ s).1.2), r.2.2, (split j κ s).2.2)) (stands_eq j κ (.inr c) s.1)
    simp only [nest, Functor.map_map] at this
    rw [nest]; erw [hh_ask, serve_map, serve_lift]
    simp only [Functor.map_map]
    exact (Functor.map_map ..).trans this
  · by_cases h : i = j
    · subst h
      have e₁ : {e : Fin 1 × S.In | (i, e.2) ∈ insert (i, x) s.2.1} = insert (0, x) {e | (i, e.2) ∈ s.2.1} := by
        ext ⟨z, y⟩; simp [Subsingleton.elim z 0]
      have : decide ((if b then i.1 else i.1 + 1) ≤ i.1) = b := by cases b <;> simp
      rw [nest, show mixed μ _ (.inr (.inr (i, x))) = _ from congrArg ((S.system U).tested μ · (.inr (.inr (i, x)))) this]; erw [hh_test]
      simp only [if_true, serve_map, serve_call, tested, _root_.map_bind, split, junked, solo]
      refine bind_congr fun y => ?_
      split
      · simp only [map_pure, e₁]
      · simp only [Functor.map_map, e₁]
        congr 1; funext u; congr 3
        · congr 1; funext e; split
          · rfl
          · exact up_ne fun q => ‹¬ _› (congrArg Prod.fst q)
        · congr 1; funext ⟨z, y⟩
          obtain rfl := Subsingleton.elim z 0
          by_cases q : y = x <;> simp [q]
    · have e₁ : {e : Fin 1 × S.In | (j, e.2) ∈ insert (i, x) s.2.1} = {e | (j, e.2) ∈ s.2.1} := by
        ext ⟨z, y⟩; simp [Ne.symm h]
      have sl {α : Type} (p : Prog Q R α) (t) : (left p).serve ((S.system (alone U)).tested (fun e => μ (j, e.2)) b) t = (·, t) <$> p :=
        (serve_left (f := call) (fun _ _ => rfl) p t).trans (by rw [via_self])
      have : decide ((if b then j.1 else j.1 + 1) ≤ i.1) = decide (j < i) := by
        have := Fin.val_ne_of_ne h
        refine decide_eq_decide.2 (.trans ?_ Fin.lt_def.symm)
        split <;> omega
      rw [nest, show mixed μ _ (.inr (.inr (i, x))) = _ from congrArg ((S.system U).tested μ · (.inr (.inr (i, x)))) this]; erw [hh_test]
      simp only [if_neg h, sl, tested, _root_.map_bind, split, junked, solo, Function.update_of_ne h]
      refine bind_congr fun y => ?_
      split
      · simp only [map_pure, e₁]
      · simp only [Functor.map_map, e₁]
        congr 1; funext u; congr 3
        · congr 1; funext e
          by_cases q : e = (i, x)
          · subst q; simp [h]
          · simp [q]
        · congr 1; funext e
          exact up_ne fun q => h (congrArg Prod.fst q).symm
theorem hybrid_law (g b A) : fixed g (((S.system (alone U)).test (fun e => μ (j, e.2)) b).run ((hybrid U j μ).run A) ()) =
    fixed g (world μ (if b then j else j + 1) A) := by
  rw [world, ← seat_law j, run_run]
  congr 1
  refine (bind_map_left _ _ _).trans (bind_congr fun y => ?_)
  erw [serve_map, serve_left (f := call) (fun _ _ => rfl), via_self, seat, Functor.map_map, Functor.map_map, bind_map_left]
  refine bind_congr fun z => .trans ?_ ((abs_bind (split j (z.2 j)) _ _ (hybrid_eq j μ b _) _ _
    fun r => pure ((r.1 ∧ ∀ e ∈ r.2.1.2.1, Fresh r.2.1.1.2.2 e) ∧ ∀ e ∈ r.2.2.2.1, Fresh r.2.2.1.2.2 e)).trans
    (bind_congr fun r => congrArg pure (propext ⟨And.left, fun h => ⟨h, fun ⟨z, x⟩ m => ?_⟩⟩)))
  · simp only [split, (seated j y z).1, (seated j y z).2, ite_self]; rfl
  · obtain rfl := Subsingleton.elim z 0
    exact fresh_proj j (h.2 _ m)
theorem pseudo_sum {E : Env Q R} (hE : Quantum.Tabled E fun _ => true) (A) : (S.system U).pseudorandom E μ A =
    ∑ j, (S.system (alone U)).pseudorandom E (fun e => μ (j, e.2)) ((hybrid U j μ).run A) := by
  have e (j : Fin U.n) : (S.system (alone U)).pseudorandom E (fun e => μ (j, e.2)) ((hybrid U j μ).run A) =
      E.Pr (world μ j A) - E.Pr (world μ (j + 1) A) := by
    rw [pseudorandom, pr_eq hE fun g => congrArg (· True) (hybrid_law j μ g true A),
      pr_eq hE fun g => congrArg (· True) (hybrid_law j μ g false A)]; rfl
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range fun k => E.Pr (world μ k A) - E.Pr (world μ (k + 1) A), sum_range_sub', pseudorandom,
    world_end μ A 0 true (by simp), world_end μ A U.n false (by simp)]

/-! ## Counts -/
theorem calls_fmap {m : Q → Bool} {p : Prog Q R α} {n} (f : α → β) (h : Law.Calls m p n) : Law.Calls m (f <$> p) n :=
  Hop.calls_add (m := 0) h fun _ => trivial
theorem calls_off {m : Q → Bool} (h : ∀ x, m x = false) (p : Prog Q R α) (n) : Law.Calls m p n :=
  calls_mono ((funext h : m = fun _ => false) ▸ calls_none p) (Nat.zero_le n)
theorem calls_lift {m} {p : Prog _ (Two R (S.system (alone U)).Reply) α} {n} (h : Law.Calls (m ∘ Sum.map id .inl) p n) :
    Law.Calls m (p.via lift) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => cases x <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem stands_calls {m : Q ⊕ (S.system (alone U)).Ask → Bool} {w : ℕ} (c s) (h : (m (.inr (toAlone U c))).toNat ≤ w)
    (h' : ∀ s, Law.Calls (m ∘ .inl) ((S.system U).host (.inr c) s) w) : Law.Calls m (stands U j (.inr c) s) w := by
  rcases c with e | (⟨i, x, a⟩ | i) | p
  exacts [Hop.calls_ite (calls_map_call _ _ h) (calls_left.2 (h' s)), Hop.calls_ite (calls_map_call _ _ h) (calls_left.2 (h' s)),
    Hop.calls_ite (calls_map_call _ _ h) (calls_left.2 (h' s)), p.elim]
theorem host_calls {k w} (h : S.Costs k w) (c s) : Law.Calls (fun _ => true) ((S.system U).host (.inr c) s) w := by
  rcases c with e | (⟨i, x, a⟩ | i) | p
  exacts [calls_fmap _ (h.2 _ _ _).1, calls_fmap _ (calls_fmap _ ((h.2 _ _ _).2 a)), trivial, p.elim]
theorem seat_calls {k w} (h : S.Costs k w) (pk) : Law.Calls (fun _ => true) (seat U j pk) (U.n * k) :=
  calls_fmap _ (calls_fmap _ (Hop.calls_each fun _ => h.1))
theorem off {G : Type} {m : Q ⊕ G → Bool} (h : ∀ y, m y → y.isRight) (x) : (m ∘ .inl) x = false :=
  Bool.eq_false_iff.2 fun e => nomatch h _ e
end Many
open Many Common Vrf.Core.System Vrf.Core.Scheme Finset in
theorem manyUsers : Laws.ManyUsers := fun Q R S U => by
  refine ⟨fun E hE => ⟨fun m => chance_le hE _ _ _ fun g a s => ?_,
    chance_le hE _ _ _ fun g a s => le_trans (by rfl) (single_le_sum (fun _ _ => zero_le) (mem_univ a.1)),
    chance_le hE _ _ _ fun g a s => le_trans (by rfl) (single_le_sum (fun _ _ => zero_le) (mem_univ a.1)),
    chance_le hE _ _ _ fun g a s => le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ a.1)), fun μ => pseudo_sum μ hE⟩,
    fun j => ⟨fun α β f => ⟨relays_of fun m hm => ⟨fun _ => calls_left.2 (calls_off (off hm) _ _), fun x s => ?_, fun _ _ => trivial⟩,
      fun k w N A hc hN => lifted_of_calls (c := embeds U j f) (o := Sum.isLeft) (a := Sum.isLeft) (n₁ := U.n * k) (n₃ := 0) (fun x s h => ?_) (fun pk => calls_left.2 (seat_calls j hc pk))
        (fun x s h => ?_) (fun _ _ => trivial) hN⟩,
      fun μ => ⟨relays_of fun m hm => ⟨fun _ => calls_fmap _ (calls_left.2 (calls_off (off hm) _ _)), fun x s => ?_, fun _ _ => trivial⟩,
      fun k w N A hc hN => lifted_of_calls (c := hybrid U j μ) (o := Sum.isLeft) (a := Sum.isLeft) (n₁ := U.n * k) (n₃ := 0) (fun x s h => ?_)
        (fun pk => calls_fmap _ (calls_left.2 (seat_calls j hc pk))) (fun x s h => ?_) (fun _ _ => trivial) hN⟩⟩⟩
  · refine (guesses_le g s (a.take m)).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [predicts, List.take_of_length_le (l := guessesOf U j m a) ((List.length_filterMap_le _ _).trans (List.length_take_le _ _))]; rfl
  · simp only [mauls, Hop.fixed_bind, Hop.fixed_pure, ← mean_ind_true, mean_bind, mean_pure]
    refine mean_mono _ fun v _ => ind_mono fun h => ⟨h.1, fun x z m => h.2.1 x z (proof_proj _ m), fun m => h.2.2.1 ?_, fun x z m => h.2.2.2 x z ?_⟩
    · obtain ⟨c, m, e⟩ := List.mem_filterMap.1 (acts_proj a.1 s.2.2 ▸ m)
      exact projA_corrupt _ e ▸ m
    · exact (mem_prove _).1 (acts_proj a.1 s.2.2 ▸ m)
  · rcases x with x | c
    exacts [calls_map_call (R := Two R (S.system (alone U)).Reply) (.inl x) (·, s) le_rfl,
      stands_calls j c s le_rfl fun _ => calls_off (off hm) _ _]
  · rcases x with x | c
    exacts [⟨call (R := Two R (S.system (alone U)).Reply) (.inl x), plain_call rfl le_rfl, rfl⟩, (nomatch h)]
  · rcases x with x | c
    exacts [absurd rfl h, stands_calls j c s (Nat.zero_le _) (host_calls hc c)]
  · rcases x with x | c | e
    exacts [calls_map_call _ _ le_rfl, calls_fmap _ (calls_lift (stands_calls j c s.1 le_rfl fun _ => calls_off (off hm) _ _)),
      Hop.calls_ite (calls_map_call _ _ le_rfl) (calls_left.2 (calls_off (off hm) _ _))]
  · rcases x with x | c
    exacts [⟨call (R := (S.system (alone U)).Tests) (.inl x), plain_call rfl le_rfl, rfl⟩, (nomatch h)]
  · rcases x with x | c | e
    · exact absurd rfl h
    · exact calls_fmap _ (calls_lift (stands_calls j c s.1 (Nat.zero_le _) (host_calls hc c)))
    · refine Hop.calls_ite (calls_map_call _ _ (Nat.zero_le _)) (calls_left.2 (Hop.calls_add (m := 0) (hc.2 _ _ _).1 fun y => ?_))
      refine Hop.calls_ite trivial (calls_fmap _ ?_)
      cases s.2.2 e
      exacts [fun _ _ => trivial, trivial]
end Vrf.Core.Proof
