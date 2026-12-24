import Shared.Complexity.Definitions.QuantifiedFormula
import Shared.Complexity.Machines.PSPACE

/-! PSPACE is polynomially many quantifiers in front of a predicate that is decided in polynomial time. -/

noncomputable section

namespace Complexity

universe u

variable {p p' : List Bool → Prop}

theorem quantified_congr {q : List Bool} (h : ∀ w, w.length = q.length → (p w ↔ p' w)) : Quantified q p ↔ Quantified q p' := by
  induction q generalizing p p' with
  | nil => exact h [] rfl
  | cons c q ih =>
    have each (b) := ih (p := fun w => p (b :: w)) (p' := fun w => p' (b :: w)) fun w hw => h (b :: w) (congrArg (· + 1) hw)
    cases c
    exacts [exists_congr each, forall_congr' each]

theorem quantified_append (q q' : List Bool) :
    Quantified (q ++ q') p ↔ Quantified q fun v => Quantified q' fun w => p (v ++ w) := by
  induction q generalizing p with
  | nil => exact .rfl
  | cons c q ih =>
    cases c
    exacts [exists_congr fun _ => ih, forall_congr' fun _ => ih]

theorem quantified_replicate_false (m : ℕ) : Quantified (List.replicate m false) p ↔ ∃ w, w.length = m ∧ p w := by
  induction m generalizing p with
  | zero => simp [Quantified]
  | succ m ih =>
    simp only [List.replicate_succ, Quantified, ih]
    exact ⟨fun ⟨b, w, h, hp⟩ => ⟨b :: w, congrArg (· + 1) h, hp⟩, fun | ⟨b :: w, h, hp⟩ => ⟨b, w, Nat.succ.inj h, hp⟩⟩

/-! ## Searching the tree of a game -/

/-- A step of the depth-first search. The state is the path, last move first, and the value if it is known. -/
def searchStep (q : List Bool) (leaf : Bool) (s : List Bool × Option Bool) : List Bool × Option Bool :=
  if s.2 = none then if s.1.length < q.length then (false :: s.1, none) else (s.1, some leaf)
  else if s.1.head? = some false ∧ s.2 = q[s.1.tail.length]? then (true :: s.1.tail, none) else (s.1.tail, s.2)

open Classical in
theorem searchStep_iterate (q rest w : List Bool) (h : q.drop w.length = rest) : ∃ t, t + 3 ≤ 2 ^ (rest.length + 2) ∧
    (fun s => searchStep q (decide (p s.1.reverse)) s)^[t] (w, none) =
      (w, some (decide (Quantified rest fun v => p (w.reverse ++ v)))) := by
  induction rest generalizing w with
  | nil => exact ⟨1, le_rfl, by simp [searchStep, Quantified, not_lt.2 (List.drop_eq_nil_iff.1 h)]⟩
  | cons c rest ih =>
    have get : q[w.length]? = some c := by rw [← List.head?_drop, h]; rfl
    have lt : w.length < q.length := (List.getElem?_eq_some_iff.1 get).1
    have drop : q.drop (w.length + 1) = rest := by rw [← List.tail_drop, h]; rfl
    obtain ⟨t₀, h₀, e₀⟩ := ih (false :: w) drop
    obtain ⟨t₁, h₁, e₁⟩ := ih (true :: w) drop
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at e₀ e₁
    have down (leaf) : searchStep q leaf (w, none) = (false :: w, none) := (ite_eq_left rfl).trans (ite_eq_left lt)
    have up (leaf b v) : searchStep q leaf (b :: w, some v) = if b = false ∧ v = c then (true :: w, none) else (w, some v) := by
      simp [searchStep, get]
    have two : 2 ^ ((c :: rest).length + 2) = 2 ^ (rest.length + 2) * 2 := rfl
    by_cases more : decide (Quantified rest fun v => p (w.reverse ++ false :: v)) = c
    · refine ⟨t₁ + (t₀ + 1 + 1) + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_add_apply, Function.iterate_succ_apply', Function.iterate_succ_apply,
        down, e₀, up, ite_eq_left ⟨rfl, more⟩, e₁, up]
      cases c <;> simp at more <;> simp [Quantified, more]
    · refine ⟨t₀ + 1 + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, down, e₀, up, ite_eq_right fun h => more h.2]
      cases c <;> simp at more <;> simp [Quantified, more]

/-- **Polynomially many quantifiers** can be evaluated in polynomial space. -/
theorem SpaceDec.quantified {α : Type u} {e : α → Tree} {q : α → List Bool} {r : α → List Bool → Prop}
    (hr : SpaceDec (ext e fun _ => List Bool) fun x => r x.1 x.2) (hq : PTime e q) :
    SpaceDec e fun a => Quantified (q a) (r a) := by
  classical
  let next (a : α) (s : List Bool × Option Bool) := searchStep (q a) (decide (r a s.1.reverse)) s
  have leaf : SpaceDec (ext e fun _ => List Bool × Option Bool) fun x => r x.1 x.2.1.reverse :=
    hr.pull (fun x : Σ _ : α, List Bool × Option Bool => ⟨x.1, x.2.1.reverse⟩) (ptree_ext.node PTime.var.fst.reverse)
  have short (a i) : ((next a)^[i] ([], none)).1.length ≤ (q a).length := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize (next a)^[i] ([], none) = s at ih
      obtain ⟨_ | ⟨b, w⟩, o⟩ := s <;> dsimp only [next, searchStep] <;> split_ifs <;> simp_all <;> omega
  have run := SpaceFun.iterate_two_pow (next := next)
    (SpaceFun.map leaf (fun x b => searchStep (q x.1) b x.2) (by unfold searchStep; ptime))
    (hq.length.addNat (.const 2)) (PTime.const ([], none)).space (((PBound.const 4).mul hq.length.pbound).add (.const 7))
    fun a i => by
      have := short a i
      generalize (next a)^[i] ([], none) = s at this
      have := Tree.size_ofBits_le s.1
      have : (enc s.2).size ≤ 5 := by rcases s.2 with _ | _ | _ <;> decide
      change (Tree.ofBits s.1).size + (enc s.2).size + 1 ≤ _
      omega
  refine (run.test (fun _ s => s.2 = some true) (.eq PTime.var.snd (.const _))).congr fun a => ?_
  obtain ⟨t, le, (eq : (next a)^[t] _ = _)⟩ := searchStep_iterate (p := r a) (q a) (q a) [] rfl
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (show t ≤ 2 ^ ((q a).length + 2) by omega)
  rw [hd, Function.iterate_add_apply, eq, Function.iterate_fixed (by simp [next, searchStep])]
  exact (Option.some_inj.trans decide_eq_true_iff).symm

/-! ## Savitch's game -/

/-- One round. The claim is that the first string leads to the second. One player names the midpoint and the other
chooses a half; these moves are read off the third string. -/
def midpointRound (m : ℕ) (s : List Bool × List Bool × List Bool) : List Bool × List Bool × List Bool :=
  if s.2.2[m]? = some true then (s.1, s.2.2.take m, s.2.2.drop (m + 1)) else (s.2.2.take m, s.2.1, s.2.2.drop (m + 1))

theorem quantified_midpointRound {step : List Bool → List Bool} (keeps : ∀ w, (step w).length = w.length) {m : ℕ} (k : ℕ)
    (u v : List Bool) (hu : u.length = m) :
    (Quantified (List.replicate k (List.replicate m false ++ [true])).flatten fun w =>
      step ((midpointRound m)^[k] (u, v, w)).1 = ((midpointRound m)^[k] (u, v, w)).2.1) ↔ step^[2 ^ k] u = v := by
  induction k generalizing u v with
  | zero => exact .rfl
  | succ k ih =>
    have length (t) : (step^[t] u).length = m := by
      induction t with
      | zero => exact hu
      | succ t ih => rw [Function.iterate_succ_apply', keeps, ih]
    have move (z : List Bool) (hz : z.length = m) (b w) :
        midpointRound m (u, v, z ++ b :: w) = bif b then (u, z, w) else (z, v, w) := by
      subst hz
      cases b <;> simp [midpointRound]
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, quantified_append, quantified_replicate_false]
    refine Iff.trans (b := ∃ z : List Bool, z.length = m ∧ step^[2 ^ k] z = v ∧ step^[2 ^ k] u = z)
      (exists_congr fun z => and_congr_right fun hz => ?_) ?_
    · rw [← ih z v hz, ← ih u z hu]
      simp only [List.singleton_append, Quantified, Bool.forall_bool, Function.iterate_succ_apply, move z hz, Bool.cond_true, Bool.cond_false]
    · rw [pow_succ, mul_two, Function.iterate_add_apply]
      exact ⟨fun ⟨_, _, h, h'⟩ => h' ▸ h, fun h => ⟨_, length _, h, rfl⟩⟩

/-- Every language in PSPACE is the set of won positions of a game of polynomial length. -/
theorem exists_game_of_mem_PSPACE {L : Lang} (h : L ∈ PSPACE) : ∃ (q : List Bool → List Bool) (r : List Bool → List Bool → Prop),
    PTime enc q ∧ (PDec (ext enc fun _ : List Bool => List Bool) fun x => r x.1 x.2) ∧ ∀ x, x ∈ L ↔ Quantified (q x) (r x) := by
  obtain ⟨start, step, c, hstart, hstep, length, keeps, spec⟩ := exists_iterate_of_mem_PSPACE h
  let m (x : List Bool) := poly c x.length
  have hm : PTime enc m := PTime.self.length.poly c
  let first (x w : List Bool) := (start x, w.take (m x), w.drop (m x))
  let last (x w : List Bool) := (midpointRound (m x))^[m x] (first x w)
  have hfirst : PTime (ext enc fun _ : List Bool => List Bool) fun x => first x.1 x.2 :=
    hstart.ptime.weaken.pair ((PTime.take hm.weaken .var).pair (PTime.drop hm.weaken .var))
  have short (x w i) : let s := (midpointRound (m x))^[i] (first x w)
      s.1.length ≤ m x ∧ s.2.1.length ≤ m x ∧ s.2.2.length ≤ w.length := by
    induction i with
    | zero => exact ⟨(length x).le, List.length_take_le .., (List.drop_sublist ..).length_le⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize (midpointRound (m x))^[i] (first x w) = s at ih
      dsimp only [midpointRound] at ih ⊢
      split <;> simp only [List.length_take, List.length_drop] <;> omega
  have hlast : PTime (ext enc fun _ : List Bool => List Bool) fun x => last x.1 x.2 :=
    PTime.iterate_of_small (f := fun x : Σ _ : List Bool, List Bool => midpointRound (m x.1)) (by unfold midpointRound; ptime)
      hm.weaken hfirst ((((PBound.const 8).mul hm.weaken.pbound).add ((PBound.const 4).mul PTime.var.length.pbound)).add (.const 5))
      fun x i _ => by
        have := short x.1 x.2 i
        generalize (midpointRound (m x.1))^[i] (first x.1 x.2) = s at this
        dsimp only at this
        have := Tree.size_ofBits_le s.1; have := Tree.size_ofBits_le s.2.1; have := Tree.size_ofBits_le s.2.2
        change (Tree.ofBits s.1).size + ((Tree.ofBits s.2.1).size + (Tree.ofBits s.2.2).size + 1) + 1 ≤ _
        omega
  refine ⟨fun x => List.replicate (m x) false ++ (List.replicate (m x) (List.replicate (m x) false ++ [true])).flatten,
    fun x w => (w.take (m x)).head? = some true ∧ step (last x w).1 = (last x w).2.1,
    (hm.replicate (.const false)).append (hm.replicate ((hm.replicate (.const false)).append (.const [true]))).flatten,
    (PDec.eq hfirst.snd.fst.head? (.const _)).and (.eq (hstep.ptime.pull _ hlast.fst) hlast.snd.fst), fun x => ?_⟩
  have guard (A : Prop) (q : List Bool) (p : List Bool → Prop) : (Quantified q fun w => A ∧ p w) ↔ A ∧ Quantified q p := by
    induction q generalizing p with
    | nil => exact .rfl
    | cons c q ih => cases c <;> simp only [Quantified, ih, Bool.forall_bool, Bool.exists_bool] <;> tauto
  have final (t) : (step^[t] (start x)).length = m x := by
    induction t with
    | zero => exact length x
    | succ t ih => rw [Function.iterate_succ_apply', keeps, ih]
  rw [spec x (2 ^ m x) le_rfl, quantified_append, quantified_replicate_false]
  refine Iff.trans (b := ∃ v : List Bool, v.length = m x ∧ v.head? = some true ∧ step^[2 ^ m x] (start x) = v)
    ⟨fun h => ⟨_, final _, h, rfl⟩, fun ⟨_, _, h, eq⟩ => eq ▸ h⟩ (exists_congr fun v => and_congr_right fun hv => ?_)
  simp only [last, first, List.take_left' hv, List.drop_left' hv, guard]
  exact and_congr_right fun _ => (quantified_midpointRound keeps _ _ v (length x)).symm

end Complexity
