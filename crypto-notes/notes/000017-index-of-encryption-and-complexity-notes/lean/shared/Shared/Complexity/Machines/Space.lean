import Shared.Complexity.PolyTime.Bridge

/-! A calculus of polynomial space. It contains polynomial time, and a loop may run for any number of rounds as long as
its state stays short. So one can go through all strings up to a given length. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)]

/-- A single term turns `e a` into `g a`, and all trees on the way have polynomial size. -/
def SpaceTree (e g : α → Tree) : Prop := ∃ (t : Term) (b : α → ℕ), PBound e b ∧ ∀ a, EvalIn (b a) t (e a) (g a)

/-- Given the code `e a`, the value `f a` is computed in polynomial space (which has to hold the result). -/
def SpaceFun (e : α → Tree) {β : α → Type} [∀ a, Coded (β a)] (f : ∀ a, β a) : Prop := SpaceTree e fun a => enc (f a)

open Classical in
/-- The predicate is decided in polynomial space. -/
def SpaceDec (e : α → Tree) (p : α → Prop) : Prop := SpaceFun e fun a => decide (p a)

theorem PTree.space {g : α → Tree} (h : PTree e g) : SpaceTree e g :=
  let ⟨t, _, hs, ev⟩ := h
  ⟨t, _, PBound.size.add hs, fun a => (ev a).evalIn le_rfl⟩

theorem SpaceTree.size {g : α → Tree} (h : SpaceTree e g) : PBound e fun a => (g a).size :=
  let ⟨_, _, hb, ev⟩ := h
  hb.of_le fun a => (ev a).size_le.2

theorem SpaceTree.pull {g : α → Tree} (h : SpaceTree e g) (φ : α' → α) (hφ : SpaceTree e' fun a => e (φ a)) :
    SpaceTree e' fun a => g (φ a) :=
  let ⟨t, _, hb, ev⟩ := h
  let ⟨t', _, hb', ev'⟩ := hφ
  ⟨.comp t t', _, hb'.add (hb.pull_of_size φ hφ.size), fun a =>
    .comp ((ev' a).mono (Nat.le_add_right ..)) ((ev (φ a)).mono (Nat.le_add_left ..))⟩

theorem SpaceTree.node {f g : α → Tree} (hf : SpaceTree e f) (hg : SpaceTree e g) :
    SpaceTree e fun a => .node (f a) (g a) := by
  obtain ⟨t, b, hb, ev⟩ := hf
  obtain ⟨t', b', hb', ev'⟩ := hg
  refine ⟨.pair t t', _, (hb.add hb').add (.const 1), fun a => ?_⟩
  have := (ev a).size_le; have := (ev' a).size_le
  exact .pair ((ev a).mono (by omega)) ((ev' a).mono (by omega)) (by simp only [Tree.size]; omega)

variable {f : ∀ a, β a} {p q : α → Prop}

theorem PTime.space (h : PTime e f) : SpaceFun e f := PTree.space h
theorem PDec.space (h : PDec e p) : SpaceDec e p := PTree.space h
theorem SpaceFun.congr {g : ∀ a, β a} (h : SpaceFun e f) (eq : ∀ a, g a = f a) : SpaceFun e g := (funext eq : g = f) ▸ h
theorem SpaceDec.congr (h : SpaceDec e p) (eq : ∀ a, q a ↔ p a) : SpaceDec e q :=
  (funext fun a => propext (eq a) : q = p) ▸ h
theorem SpaceFun.size (h : SpaceFun e f) : PSize e f := SpaceTree.size h
theorem SpaceFun.pull (h : SpaceFun e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : SpaceFun e' fun a => f (φ a) :=
  SpaceTree.pull h φ hφ.space
theorem SpaceDec.pull (h : SpaceDec e p) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : SpaceDec e' fun a => p (φ a) :=
  SpaceTree.pull h φ hφ.space
theorem SpaceFun.pair {g : ∀ a, γ a} (hf : SpaceFun e f) (hg : SpaceFun e g) : SpaceFun e fun a => (f a, g a) :=
  SpaceTree.node hf hg
protected theorem SpaceDec.decide [∀ a, Decidable (p a)] (h : SpaceDec e p) : SpaceFun e fun a => decide (p a) :=
  SpaceFun.congr h fun _ => decide_eq_decide.2 .rfl

/-- A computed value is substituted for the last variable. -/
theorem SpaceFun.subst {g : ∀ a, β a → γ a} (hg : SpaceFun (ext e β) fun x => g x.1 x.2) (hf : SpaceFun e f) :
    SpaceFun e fun a => g a (f a) := SpaceTree.pull hg (fun a => ⟨a, f a⟩) (PTree.self.space.node hf)
theorem SpaceDec.subst {r : ∀ a, β a → Prop} (hr : SpaceDec (ext e β) fun x => r x.1 x.2) (hf : SpaceFun e f) :
    SpaceDec e fun a => r a (f a) := SpaceTree.pull hr (fun a => ⟨a, f a⟩) (PTree.self.space.node hf)

/-- Polynomial time applied to a value computed in polynomial space. -/
theorem SpaceFun.map (hf : SpaceFun e f) (g : ∀ a, β a → γ a) (hg : PTime (ext e β) fun x => g x.1 x.2) :
    SpaceFun e fun a => g a (f a) := hg.space.subst hf
theorem SpaceFun.test (hf : SpaceFun e f) (r : ∀ a, β a → Prop) (hr : PDec (ext e β) fun x => r x.1 x.2) :
    SpaceDec e fun a => r a (f a) := hr.space.subst hf

protected theorem SpaceDec.not (h : SpaceDec e p) : SpaceDec e fun a => ¬p a :=
  (SpaceFun.test h (fun _ b => b = false) (.eq .var (.const _))).congr fun _ => by simp
protected theorem SpaceDec.and (hp : SpaceDec e p) (hq : SpaceDec e q) : SpaceDec e fun a => p a ∧ q a :=
  ((SpaceFun.pair hp hq).test (fun _ b => b = (true, true)) (.eq .var (.const _))).congr fun _ => by simp
protected theorem SpaceDec.or (hp : SpaceDec e p) (hq : SpaceDec e q) : SpaceDec e fun a => p a ∨ q a :=
  (hp.not.and hq.not).not.congr fun _ => by tauto
protected theorem SpaceDec.imp (hp : SpaceDec e p) (hq : SpaceDec e q) : SpaceDec e fun a => p a → q a :=
  (hp.not.or hq).congr fun _ => by tauto
protected theorem SpaceDec.iff (hp : SpaceDec e p) (hq : SpaceDec e q) : SpaceDec e fun a => p a ↔ q a :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ => iff_iff_implies_and_implies

/-- **A loop** through the states `σ a 0, …, σ a (n a)`, which stops at the first state that passes a test. There is no
bound on the number of rounds. -/
theorem SpaceFun.loop {σ : ∀ a, ℕ → β a} {n b : α → ℕ} {next : ∀ a, β a → β a} {stop : ∀ a, β a → Prop}
    (start : SpaceFun e fun a => σ a 0) (hnext : SpaceFun (ext e β) fun x => next x.1 x.2)
    (hstop : SpaceDec (ext e β) fun x => stop x.1 x.2) (hb : PBound e b)
    (small : ∀ a, ∀ i ≤ n a, (enc (σ a i)).size ≤ b a)
    (go : ∀ a, ∀ i < n a, ¬stop a (σ a i) ∧ σ a (i + 1) = next a (σ a i)) (last : ∀ a, stop a (σ a (n a))) :
    SpaceFun e fun a => σ a (n a) := by
  obtain ⟨t₀, b₀, h₀, ev₀⟩ := PTree.self.space.node start
  obtain ⟨t₁, b₁, h₁, ev₁⟩ := (ptree_ext (e := e) (ι := β)).space.node hnext
  obtain ⟨t₂, b₂, h₂, ev₂⟩ := hstop.not
  obtain ⟨B, hB, le⟩ := PBound.uniform (m := fun a x => b₁ ⟨a, x⟩ + b₂ ⟨a, x⟩) (h₁.add h₂) hb
  have rest (a j i) (h : i + j = n a) :
      EvalIn (B a) (.loop t₂ t₁) (ext e β ⟨a, σ a i⟩) (ext e β ⟨a, σ a (n a)⟩) := by
    induction j generalizing i with
    | zero =>
      obtain rfl : i = n a := h
      have := le a _ (small a _ le_rfl)
      have test := (ev₂ ⟨a, σ a (n a)⟩).mono (S' := B a) (by omega)
      simp only [last a, not_true_eq_false, decide_false] at test
      exact .done test
    | succ j ih =>
      have := le a _ (small a i (by omega))
      obtain ⟨live, eq⟩ := go a i (by omega)
      have later := ih (i + 1) (by omega)
      rw [eq] at later
      exact .again ((ev₂ ⟨a, σ a i⟩).mono (by omega)) (by simpa [enc_bool_eq_nil] using live)
        ((ev₁ ⟨a, σ a i⟩).mono (by omega)) later
  refine ⟨.comp .snd (.comp (.loop t₂ t₁) t₀), _, h₀.add hB, fun a => ?_⟩
  have run := (rest a _ 0 (Nat.zero_add _)).mono (Nat.le_add_left _ (b₀ a))
  exact .comp (.comp ((ev₀ a).mono (Nat.le_add_right ..)) run) (.snd run.size_le.2)

/-! ## Going through all strings -/

/-- The position of a string when the strings are listed by length: `[], [0], [1], [0,0], [1,0], …`. -/
def stringRank : List Bool → ℕ
  | [] => 0
  | b :: w => 2 * stringRank w + 1 + b.toNat

/-- The next string in that order. -/
def nextString : List Bool → List Bool
  | [] => [false]
  | false :: w => true :: w
  | true :: w => false :: nextString w

/-- The string at the position `i`. -/
def stringAt : ℕ → List Bool
  | 0 => []
  | i + 1 => nextString (stringAt i)

theorem stringRank_nextString (w : List Bool) : stringRank (nextString w) = stringRank w + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [nextString, stringRank, ih, Bool.toNat_true, Bool.toNat_false] <;> omega

theorem stringRank_injective : Function.Injective stringRank := by
  intro v w h
  induction v generalizing w with
  | nil => cases w; rfl; simp only [stringRank] at h; omega
  | cons b v ih =>
    cases w with
    | nil => simp only [stringRank] at h; omega
    | cons c w =>
      cases b <;> cases c <;> simp only [stringRank, Bool.toNat_true, Bool.toNat_false] at h <;>
        first | (exfalso; omega) | exact congrArg _ (ih (by omega))

@[simp] theorem stringRank_stringAt (i : ℕ) : stringRank (stringAt i) = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [stringAt, stringRank_nextString, ih]

@[simp] theorem stringAt_stringRank (w : List Bool) : stringAt (stringRank w) = w :=
  stringRank_injective (stringRank_stringAt _)

theorem stringRank_bounds (w : List Bool) : 2 ^ w.length ≤ stringRank w + 1 ∧ stringRank w + 1 < 2 ^ (w.length + 1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have := b.toNat_le
    simp only [stringRank, List.length_cons, pow_succ] at ih ⊢
    omega

theorem stringRank_replicate (m : ℕ) : stringRank (List.replicate m false) + 1 = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, stringRank, Bool.toNat_false, pow_succ]; omega

theorem stringRank_lt_iff {w : List Bool} {m : ℕ} : stringRank w < stringRank (List.replicate m false) ↔ w.length < m := by
  have := stringRank_bounds w
  have := stringRank_replicate m
  rcases lt_or_ge w.length m with h | h
  · have : 2 ^ (w.length + 1) ≤ 2 ^ m := Nat.pow_le_pow_right two_pos h
    omega
  · have : 2 ^ m ≤ 2 ^ w.length := Nat.pow_le_pow_right two_pos h
    omega

theorem length_le_of_stringRank_le {v w : List Bool} (h : stringRank v ≤ stringRank w) : v.length ≤ w.length :=
  Nat.le_of_lt_succ (stringRank_lt_iff.1 (h.trans_lt (stringRank_lt_iff.2 (Nat.lt_succ_self _))))

@[ptime] protected theorem PTime.nextString {w : α → List Bool} (h : PTime e w) : PTime e fun a => nextString (w a) := by
  have eq (w : List Bool) : nextString w =
      List.replicate (w.idxOf false) false ++ Decidable.decide (w.idxOf false < w.length) :: w.drop (w.idxOf false + 1) := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [nextString, ih, List.idxOf_cons, List.replicate_succ]
  have k : PTime e fun a => (w a).idxOf false := .idxOf (.const false) h
  simp only [eq]
  ptime

/-- **A loop through all strings before `w a`.** Round `i` is told the string `stringAt i`. -/
theorem SpaceFun.recurrence {σ : ∀ a, ℕ → β a} {next : ∀ a, List Bool × β a → β a} {w : α → List Bool} {b : α → ℕ}
    (h : ∀ a, ∀ i < stringRank (w a), σ a (i + 1) = next a (stringAt i, σ a i)) (hw : PTime e w)
    (start : SpaceFun e fun a => σ a 0) (hnext : SpaceFun (ext e fun a => List Bool × β a) fun x => next x.1 x.2)
    (hb : PBound e b) (small : ∀ a, ∀ i ≤ stringRank (w a), (enc (σ a i)).size ≤ b a) :
    SpaceFun e fun a => σ a (stringRank (w a)) := by
  refine (SpaceFun.loop (σ := fun a i => (stringAt i, σ a i)) (n := fun a => stringRank (w a))
    (next := fun a x => (nextString x.1, next a x)) (stop := fun a x => x.1 = w a) ((PTime.const _).space.pair start)
    (PTime.var.fst.nextString.space.pair hnext) (PDec.eq PTime.var.fst hw.weaken).space
    ((((PBound.const 4).mul hw.length.pbound).add hb).add (.const 2)) (fun a i hi => ?_)
    (fun a i hi => ⟨fun eq => ?_, congrArg _ (h a i hi)⟩) fun a => stringAt_stringRank _).map (fun _ x => x.2) PTime.var.snd
  · have := small a i hi
    have := Tree.size_ofBits_le (stringAt i)
    have := length_le_of_stringRank_le ((stringRank_stringAt i).trans_le hi)
    change (Tree.ofBits (stringAt i)).size + (enc (σ a i)).size + 1 ≤ _
    omega
  · exact hi.ne ((stringRank_stringAt i).symm.trans (congrArg stringRank eq))

/-- **Exponentially many iterations** of a map whose orbit stays short. -/
theorem SpaceFun.iterate_two_pow {next : ∀ a, β a → β a} {m b : α → ℕ}
    (hnext : SpaceFun (ext e β) fun x => next x.1 x.2) (hm : PTime e m) (hf : SpaceFun e f) (hb : PBound e b)
    (small : ∀ a i, (enc ((next a)^[i] (f a))).size ≤ b a) : SpaceFun e fun a => (next a)^[2 ^ m a] (f a) :=
  (SpaceFun.recurrence (σ := fun a i => (next a)^[i] (f a)) (next := fun a x => next a x.2)
    (fun _ _ _ => Function.iterate_succ_apply' ..) (hm.replicate (.const false)).nextString hf
    (hnext.pull (fun x : Σ a, List Bool × β a => ⟨x.1, x.2.2⟩) (ptree_ext.node PTime.var.snd)) hb
    fun a i _ => small a i).congr fun a => by rw [stringRank_nextString, stringRank_replicate]

variable {r : α → List Bool → Prop} {m : α → ℕ}

open Classical in
/-- **The first string** of length at most `m a` that has a property, if there is one. -/
theorem SpaceDec.exists_find (hr : SpaceDec (ext e fun _ => List Bool) fun x => r x.1 x.2) (hm : PTime e m) :
    ∃ g : α → Option (List Bool), SpaceFun e g ∧ ∀ a, (g a = none → ∀ w, w.length ≤ m a → ¬r a w) ∧
      ∀ w, g a = some w → w.length ≤ m a ∧ r a w ∧ ∀ v, stringRank v < stringRank w → ¬r a v := by
  let σ (a : α) (i : ℕ) : Option (List Bool) := Nat.rec (motive := fun _ => Option (List Bool)) none
    (fun i (o : Option (List Bool)) => if o = none ∧ decide (r a (stringAt i)) = true then some (stringAt i) else o) i
  have succ (a : α) (i : ℕ) :
    σ a (i + 1) = if σ a i = none ∧ decide (r a (stringAt i)) = true then some (stringAt i) else σ a i := rfl
  have spec (a : α) (i : ℕ) : (σ a i = none → ∀ w, stringRank w < i → ¬r a w) ∧
      ∀ w, σ a i = some w → stringRank w < i ∧ r a w ∧ ∀ v, stringRank v < stringRank w → ¬r a v := by
    induction i with
    | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => nomatch h⟩
    | succ i ih =>
      rw [succ]
      split
      next h =>
        refine ⟨nofun, fun w hw => ?_⟩
        cases hw
        exact ⟨by simp, of_decide_eq_true h.2, by simpa using ih.1 h.1⟩
      next h =>
        refine ⟨fun no w hw yes => ?_, fun w hw => ⟨Nat.lt_succ_of_lt (ih.2 w hw).1, (ih.2 w hw).2⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hw with lt | rfl
        exacts [ih.1 no w lt yes, h ⟨no, by simpa using yes⟩]
  have test : SpaceDec (ext e fun _ => List Bool × Option (List Bool)) fun x => r x.1 x.2.1 :=
    hr.pull (fun x : Σ _ : α, List Bool × Option (List Bool) => ⟨x.1, x.2.1⟩) (ptree_ext.node PTime.var.fst)
  refine ⟨_, SpaceFun.recurrence (σ := σ) (next := fun a x => if x.2 = none ∧ decide (r a x.1) = true then some x.1 else x.2)
    (fun _ _ _ => rfl) (hm.succ.replicate (.const false)) (PTime.const none).space
    (SpaceFun.map test (fun x b => if x.2.2 = none ∧ b = true then some x.2.1 else x.2.2) (by ptime))
    (((PBound.const 4).mul hm.pbound).add (.const 3)) fun a i hi => ?_, fun a =>
    ⟨fun no w hw => (spec a _).1 no w (stringRank_lt_iff.2 (Nat.lt_succ_of_le hw)), fun w hw =>
      ((spec a (stringRank (List.replicate (m a).succ false))).2 w hw).imp_left fun h =>
        Nat.le_of_lt_succ (stringRank_lt_iff.1 h)⟩⟩
  cases h : σ a i with
  | none => exact Nat.succ_le_succ (Nat.zero_le _)
  | some w =>
    have := stringRank_lt_iff.1 (((spec a i).2 w h).1.trans_le hi)
    have := Tree.size_ofBits_le w
    change (Tree.ofBits w).size + 1 + 1 ≤ _
    omega

/-- **Quantifiers over short strings.** -/
theorem SpaceDec.ex (hr : SpaceDec (ext e fun _ => List Bool) fun x => r x.1 x.2) (hm : PTime e m) :
    SpaceDec e fun a => ∃ w, w.length ≤ m a ∧ r a w :=
  let ⟨_, hg, spec⟩ := hr.exists_find hm
  (hg.test (fun _ o => o ≠ none) (.ne .var .none)).congr fun a =>
    ⟨fun ⟨w, short, yes⟩ no => (spec a).1 no w short yes, fun h =>
      let ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
      ⟨w, ((spec a).2 w hw).1, ((spec a).2 w hw).2.1⟩⟩

theorem SpaceDec.all (hr : SpaceDec (ext e fun _ => List Bool) fun x => r x.1 x.2) (hm : PTime e m) :
    SpaceDec e fun a => ∀ w, w.length ≤ m a → r a w :=
  (hr.not.ex (r := fun a w => ¬r a w) hm).not.congr fun _ => by simp

end Complexity
