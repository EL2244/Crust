import TreeOpenings
/-! Chains, the events Triple and Long, and Theorem 9 for any round-by-round protocol over the trees. -/
open Finset BigOperators Sum
namespace OracleChains
set_option linter.unusedSectionVars false
variable {Fs Ad Pay Dt Lb Pos Y Dat : Type} [Fintype Y] [Nonempty Y]
local notation "In" => (Fs × Ad × Pay) ⊕ (ℕ × Y × Dat)
local notation "Log" => List (In × Y)

def top (ak : Y) : List (Dat × Y) → Y
  | [] => ak
  | e :: _ => e.2
/-- chain from ak, newest call first; call i has input (i, state, data) -/
inductive Ch (D : Log) (ak : Y) : List (Dat × Y) → Prop
  | nil : Ch D ak []
  | cons {l d y} : Ch D ak l → (inr (l.length, top ak l, d), y) ∈ D → Ch D ak ((d, y) :: l)
def Hit (D : Log) (i : ℕ) (y : Y) : Prop :=
  (∃ st d, (inr (i, st, d), y) ∈ D) ∨ ∃ d y', (inr (i + 1, y, d), y') ∈ D
def NoLong : Log → Prop
  | [] => True
  | (inl _, _) :: D => NoLong D
  | (inr z, y) :: D => NoLong D ∧ ¬ Hit D z.1 y
lemma NoLong.tail {e} {D : Log} (h : NoLong (e :: D)) : NoLong D := by
  obtain ⟨z | z, y⟩ := e; exacts [h, h.1]
lemma NoLong.uniq {D : Log} (h : NoLong D) {i st d st' d' y} (a : (inr (i, st, d), y) ∈ D)
    (b : (inr (i, st', d'), y) ∈ D) : st = st' ∧ d = d' := by
  induction D with
  | nil => simp at a
  | cons e D ih =>
    rcases List.mem_cons.1 a with rfl | a' <;> rcases List.mem_cons.1 b with b' | b'
    · simp_all
    · exact absurd (.inl ⟨_, _, b'⟩) h.2
    · subst b'; exact absurd (.inl ⟨_, _, a'⟩) h.2
    · exact ih h.tail a' b'
lemma Ch.uniq {D : Log} (h : NoLong D) {ak ak' l l'} (a : Ch D ak l) (b : Ch D ak' l')
    (e : l.length = l'.length) (t : top ak l = top ak' l') : ak = ak' ∧ l = l' := by
  induction a generalizing l' with
  | nil => cases b with
    | nil => exact ⟨t, rfl⟩
    | cons => simp at e
  | cons _ m ih => cases b with
    | nil => simp at e
    | cons b m' =>
      simp only [List.length_cons, add_left_inj, top] at e t
      subst t
      obtain ⟨q, rfl⟩ := h.uniq (e ▸ m) m'
      obtain ⟨rfl, rfl⟩ := ih b e q
      exact ⟨rfl, rfl⟩
lemma Ch.suffix {D : Log} {ak} (l' : List (Dat × Y)) {l} (a : Ch D ak (l' ++ l)) : Ch D ak l := by
  induction l' with
  | nil => exact a
  | cons e l' ih => cases a with | cons a _ => exact ih a
lemma Ch.short {D : Log} {z y ak l} (a : Ch ((inl z, y) :: D) ak l) : Ch D ak l := by
  induction a with
  | nil => exact .nil
  | cons _ m ih => exact .cons ih (by simpa using m)
/-- outside Long a new chain entry can only sit on top of a complete old chain -/
lemma Ch.new {D : Log} {i st d y ak l} (h : ¬ Hit D i y) (a : Ch ((inr (i, st, d), y) :: D) ak l) :
    Ch D ak l ∨ ∃ l0, l = (d, y) :: l0 ∧ Ch D ak l0 ∧ l0.length = i ∧ top ak l0 = st := by
  induction a with
  | nil => exact .inl .nil
  | cons _ m ih =>
    rcases ih with ih | ⟨l0, rfl, -, rfl, -⟩ <;> rcases List.mem_cons.1 m with m | m
    · simp only [Prod.mk.injEq, inr.injEq] at m
      exact .inr ⟨_, by rw [m.1.2.2, m.2], ih, m.1.1, m.1.2.1⟩
    · exact .inl (.cons ih m)
    · simp at m
    · exact absurd (.inr ⟨_, _, m⟩) h
lemma Pr_hit (D : Log) (i : ℕ) : Pr (Hit D i) ≤ 1 / Fintype.card Y * D.length := by
  classical
  refine (Pr_ex (D.map fun e => e.1.elim (fun _ => e.2) fun z => if z.1 = i then e.2 else z.2.1).toFinset
    (fun v y => y = v) ?_ (π := 1 / Fintype.card Y) fun v _ => by simp [Pr_eq]).trans ?_
  · rintro y (⟨_, _, m⟩ | ⟨_, _, m⟩) <;>
      exact ⟨y, List.mem_toFinset.2 (List.mem_map.2 ⟨_, m, by simp⟩), rfl⟩
  · rw [mul_comm]; gcongr; exact (List.toFinset_card_le _).trans (by simp)
theorem long (A : Log → In) (Q : ℕ) :
    Ex (step A) Q (fun D => χ (¬ NoLong D)) [] ≤ Q.choose 2 * (1 / Fintype.card Y) := by
  refine (enter (a := 0) (b := 1 / Fintype.card Y) (X := fun D => D.length) (by positivity) [] (χ_neg (by simp [NoLong])).le (by simp)
    (Sys.len_step A) (fun D => ?_) Q).trans_eq (by simp)
  have n0 : (0 : ℝ) ≤ 0 + 1 / Fintype.card Y * D.length := by positivity
  rcases step_cases A D with e | e <;> rw [e]
  · simpa using n0
  rcases A D with z | z
  · simpa [NoLong] using n0
  · refine le_trans ?_ (add_le_add_right ((Pr_hit D z.1).trans_eq (zero_add _).symm) _)
    refine (expect_le_expect fun y _ => χ_or (q := ¬ NoLong D) (r := Hit D z.1 y) ?_).trans_eq ?_
    · exact fun h => (not_and_or.1 h).imp_right not_not.1
    · rw [expect_add_distrib, Fintype.expect_const]; rfl

variable (T : Tr Ad Pay Dt Lb Pos Y)
open Classical in
/-- the tree entries with address salt f -/
noncomputable def sel (f : Fs) : Log → List (((Ad × Pay) ⊕ Empty) × Y)
  | [] => []
  | (inl z, y) :: D => if z.1 = f then (inl z.2, y) :: sel f D else sel f D
  | (inr _, _) :: D => sel f D
/-- no Triple among the tree entries of the log -/
def Tr.Spread (D : Log) : Prop := ∀ f, T.NoTriple (sel f D)
variable {T} in
lemma Tr.Spread.tail {e} {D : Log} (h : T.Spread (e :: D)) : T.Spread D := fun f => by
  have := h f
  obtain ⟨z | z, y⟩ := e <;> rw [sel] at this
  · split_ifs at this
    exacts [this.tail, this]
  · exact this
/-- the number of entries with salt and address a, and label b -/
@[irreducible] noncomputable def Tr.cnt (a : Fs × Ad) (b : Lb) (D : Log) : ℕ := (T.pre a.2 b (sel a.1 D)).length
lemma Tr.cnt_nil (a : Fs × Ad) (b) : T.cnt a b ([] : Log) = 0 := by simp [Tr.cnt, sel, Tr.pre]
lemma Tr.cnt_inr (a : Fs × Ad) (b z y) (D : Log) : T.cnt a b ((inr z, y) :: D) = T.cnt a b D := by
  simp only [Tr.cnt, sel]
open Classical in
lemma Tr.cnt_inl (a' : Fs × Ad) (b f a pay y) (D : Log) : T.cnt a' b ((inl (f, a, pay), y) :: D) =
    if (f, a) = a' ∧ T.lab a'.2 y = b then T.cnt a' b D + 1 else T.cnt a' b D := by
  obtain ⟨f', a'⟩ := a'
  by_cases g : f = f' <;> simp [Tr.cnt, sel, g, Tr.pre]
  split_ifs <;> simp
/-- k+1 entries with one salt, one address in the class P and one label -/
theorem triple [Fintype Fs] [Fintype Ad] [Fintype Lb] (A : Log → In) (P : Finset (Fs × Ad)) {q : ℝ} (q0 : 0 ≤ q)
    (hq : ∀ a ∈ P, ∀ b, Pr (T.lab a.2 · = b) ≤ q) (Q k : ℕ) :
    Ex (step A) Q (fun D => χ (∃ a ∈ P, ∃ b, k + 1 ≤ (T.cnt a b D))) [] ≤
      Q.choose (k + 1) * q ^ k := by
  classical
  set Ψ : ℕ → Log → ℝ := fun j D => ∑ a ∈ P, ∑ b, ((T.cnt a b D).choose j : ℝ)
  have Ψ0 : ∀ j D, 0 ≤ Ψ j D := fun j D => by positivity
  have t := tower (nx := step A) (fun j => Nat.casesOn j 1 fun j => Ψ (j + 1))
    (fun j => Nat.casesOn j 1 fun _ => q)
    (by rintro (_ | _) <;> simp [q0]) (k + 1) [] (by simp) (by simp [Ψ, Tr.cnt_nil]) (fun j _ D => by
      rcases step_cases A D with e | e <;> rw [e]
      · cases j <;> simp [mul_nonneg q0 (Ψ0 _ _)]
      rcases A D with ⟨f, a, pay⟩ | z
      swap
      · have : ∀ y, Ψ (j + 1) ((inr z, y) :: D) = Ψ (j + 1) D := fun _ => by simp only [Ψ, Tr.cnt_inr]
        cases j <;> simp [this, mul_nonneg q0 (Ψ0 _ _)]
      have c : ∀ y, Ψ (j + 1) ((inl (f, a, pay), y) :: D) = Ψ (j + 1) D + ∑ a' ∈ P, ∑ b,
          ((T.cnt a' b D).choose j : ℝ) * χ ((f, a) = a' ∧ T.lab a'.2 y = b) := fun y => by
        simp only [Ψ, ← sum_add_distrib]
        refine sum_congr rfl fun a' _ => sum_congr rfl fun b _ => ?_
        rw [Tr.cnt_inl]
        split_ifs with h
        · rw [χ_pos h, Nat.choose_succ_succ']; push_cast; ring
        · rw [χ_neg h]; simp
      simp only [c, expect_add_distrib, Fintype.expect_const, add_le_add_iff_left]
      cases j with
      | zero =>
        refine expect_le univ_nonempty fun y _ => ?_
        simp [χ, ite_and]; split_ifs <;> simp
      | succ j =>
        simp only [expect_sum_comm, Ψ, mul_sum, ← mul_expect]
        refine sum_le_sum fun a' ha => sum_le_sum fun b _ => ?_
        rw [mul_comm]; gcongr
        exact le_trans (Pr_mono (q := fun y => T.lab a'.2 y = b) fun y h => h.2) (hq a' ha b)) Q (k + 1) le_rfl
  refine (Ex_mono Q (fun D => χ_le (Ψ0 _ _) ?_) _).trans (t.trans_eq (by rw [prod_range_succ']; simp))
  rintro ⟨a, ha, b, h⟩
  refine le_trans ?_ (single_le_sum (f := fun a => ∑ b, ((T.cnt a b D).choose (k + 1) : ℝ))
    (fun _ _ => by positivity) ha)
  exact le_trans (by exact_mod_cast Nat.choose_pos h) (single_le_sum
    (f := fun b => ((T.cnt a b D).choose (k + 1) : ℝ)) (fun _ _ => by positivity) (mem_univ b))

def Tr.Small (c : ℕ × ℕ) (Λ : Set (Pos × List Dt)) : Prop :=
  ∀ P n, Le P n → Le {b | b ∈ Λ ∧ b.1 ∈ P} (n * T.kk 0 T.h + c.1 + c.2 * T.kk 1 T.h)

/-- a Fiat-Shamir protocol on the chain: call n1 completes the commitment; B is the bad predicate of a transcript -/
structure Proto (Fs Dat : Type) where
  n1 : ℕ
  salt : Dat → List (Dat × Y) → Fs
  root : Dat → List (Dat × Y) → Ad → Lb
  B : Y → List (Dat × Y) → Set (Pos × List Dt) → Prop
  ε : ℕ × ℕ → ℝ
  ε0 : ∀ c, 0 ≤ ε c
  rbr : ∀ ak l d Λ c, T.Small c Λ → (∀ l2, l2 <:+ l → n1 < l2.length → ¬ B ak l2 Λ) →
    Pr (fun y => B ak ((d, y) :: l) Λ) ≤ ε c
  mono : ∀ ak l Λ Λ', Λ ⊆ Λ' → (∀ b ∈ Λ', ∃ w, (b.1, w) ∈ Λ ∧ w.getLast? = b.2.getLast?) →
    B ak l Λ → B ak l Λ'
  q : Fin T.h → ℝ
  q0 : ∀ l, 0 ≤ q l
  hq : ∀ a b, Pr (T.lab a · = b) ≤ q (T.lvl a)

namespace Proto
variable {T} (Γ : Proto T Fs Dat) (D0 : List (((Fs × Ad × Pay) ⊕ (ℕ × Y × Dat)) × Y))
/-- the commitment ρ is V-lost: transcripts are read in D, and descents in D and D0 -/
def bad (D : Log) (ρ : Y) (V : Finset (Pos × List Dt)) : Prop :=
  ∃ ak l0 d l', l0.length = Γ.n1 ∧ Ch D ak (l' ++ (d, ρ) :: l0) ∧
    Γ.B ak (l' ++ (d, ρ) :: l0) (T.Lam (sel (Γ.salt d l0) (D ++ D0)) V (Γ.root d l0))
def att (D : Log) (e : In × Y) (ρ : Y) : Prop :=
  ∃ a pay ak l0 d, e.1 = inl (Γ.salt d l0, a, pay) ∧ l0.length = Γ.n1 ∧ Ch D ak ((d, ρ) :: l0) ∧
    T.Att (sel (Γ.salt d l0) (D ++ D0)) (Γ.root d l0) a e.2
open Classical in
noncomputable def commits : Log → Finset Y
  | [] => ∅
  | (inl _, _) :: D => commits D
  | (inr _, y) :: D => insert y (commits D)
lemma mem_commits {D : Log} {z y} (h : (inr z, y) ∈ D) : y ∈ commits D := by
  induction D with
  | nil => simp at h
  | cons e D ih => obtain ⟨z | z, y⟩ := e <;> simp [commits] at h ⊢ <;> tauto
lemma reach {D : Log} (h : T.Spread (D ++ D0) ∧ NoLong D) (f a pay ρ) : ∃ B : Finset Lb,
    B.card ≤ T.kk (T.lvl a + 1) T.h ∧ ∀ y, Γ.att D0 D (inl (f, a, pay), y) ρ → T.lab a y ∈ B := by
  by_cases q : ∃ ak l0 d, l0.length = Γ.n1 ∧ Ch D ak ((d, ρ) :: l0)
  · obtain ⟨ak, l0, d, e, c⟩ := q
    refine (Tr.reach (h.1 (Γ.salt d l0)) (Γ.root d l0) a).imp fun B hB => ⟨hB.1, ?_⟩
    rintro y ⟨_, _, ak', l0', d', ⟨⟩, e', c', t⟩
    obtain ⟨-, ⟨⟩⟩ := c.uniq h.2 c' (by simp [e, e']) rfl
    exact hB.2 y t
  · exact ⟨∅, by simp, fun y ⟨_, _, ak, l0, d, _, e, c, _⟩ => absurd ⟨ak, l0, d, e, c⟩ q⟩

noncomputable def sys (nxl : Fin T.h → ℕ × ℕ → ℕ × ℕ) (hn : ∀ l c, T.nx l.1 c ≤ nxl l c) :
    Sys In Y Y (Finset (Pos × List Dt)) (ℕ × ℕ) (Fin T.h) where
  ty z := z.elim (fun z => some (T.lvl z.2.1)) fun _ => none
  ok D := T.Spread (D ++ D0) ∧ NoLong D
  ok_tail h := ⟨Tr.Spread.tail h.1, h.2.tail⟩
  bad := Γ.bad D0
  bad_nil := by rintro ρ V ⟨ak, l0, d, l', -, c, -⟩; cases c.suffix with | cons _ m => simp at m
  att := Γ.att D0
  commits := commits
  commits_nil := rfl
  commits_mono := by rintro ⟨z | z, y⟩ D <;> simp [commits]
  commits_cons := by rintro ⟨z | z, y⟩ D <;> exact ⟨y, by simp +contextual [commits]⟩
  att_commit := by
    rintro D e ρ ⟨a, pay, ak, l0, d, h, -, c, -⟩
    cases c with | cons _ m => exact ⟨mem_commits m, by simp [h]⟩
  cls := T.cls
  nxl := nxl
  ε := Γ.ε
  π l := T.kk (l + 1) T.h * Γ.q l
  freshBad := by
    rintro D (z | ⟨i, st, d⟩) c V o hz hV
    · simp at hz
    have sm : ∀ f root, T.Small c (T.Lam (sel f (D ++ D0)) V root) := fun f root P n => Tr.Lam_le (o.1 f) hV root
    have nw : ∀ y ρ, NoLong ((inr (i, st, d), y) :: D) → Γ.bad D0 ((inr (i, st, d), y) :: D) ρ V →
        Γ.bad D0 D ρ V ∨ ∃ ak l0 d0 l' l, l0.length = Γ.n1 ∧ l' ++ (d0, ρ) :: l0 = (d, y) :: l ∧ Ch D ak l ∧
          l.length = i ∧ top ak l = st ∧ Γ.B ak ((d, y) :: l) (T.Lam (sel (Γ.salt d0 l0) (D ++ D0)) V (Γ.root d0 l0)) := by
      rintro y ρ n ⟨ak, l0, d0, l', e, c, b⟩
      exact (c.new n.2).imp (fun c => ⟨ak, l0, d0, l', e, c, b⟩) fun ⟨l, e1, e2, e3, e4⟩ =>
        ⟨ak, l0, d0, l', l, e, e1, e2, e3, e4, e1 ▸ b⟩
    by_cases q : ∃ y ρ ak l0 d0 l' l, ¬ Γ.bad D0 D ρ V ∧ l0.length = Γ.n1 ∧
        l' ++ (d0, ρ) :: l0 = (d, y) :: l ∧ Ch D ak l ∧ l.length = i ∧ top ak l = st
    swap
    · refine ⟨fun _ => False, (Pr_false (by simp)).trans_le (Γ.ε0 c), fun y n => ⟨y, fun ρ b => .inl ?_⟩⟩
      by_contra nb
      obtain ⟨ak, l0, d0, l', l, h⟩ := (nw y ρ n.2 b).resolve_left nb
      exact q ⟨y, ρ, ak, l0, d0, l', l, nb, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    obtain ⟨y0, ρ0, ak, l0, d0, l', l, nb, e, e1, c0, rfl, rfl⟩ := q
    refine ⟨_, Γ.rbr ak l d _ c (sm (Γ.salt d0 l0) (Γ.root d0 l0)) fun l2 s n b => nb ?_, fun y n =>
      ⟨if l' = [] then y else ρ0, fun ρ b => (nw y ρ n.2 b).imp_right ?_⟩⟩
    · obtain ⟨l3, rfl⟩ := List.suffix_of_suffix_length_le (l₁ := (d0, ρ0) :: l0) ⟨l', e1⟩
        (s.trans (List.suffix_cons _ _)) (by simp; omega)
      obtain ⟨l4, rfl⟩ := s
      exact ⟨ak, l0, d0, l3, e, c0.suffix, b⟩
    · rintro ⟨ak', l1, d1, l'', l2, f, f1, c1, f2, f3, b⟩
      obtain ⟨rfl, rfl⟩ := c1.uniq o.2 c0 f2 f3
      have g := congrArg List.length e1
      have g' := congrArg List.length f1
      rcases l' with _ | ⟨x, l'⟩ <;> rcases l'' with _ | ⟨x', l''⟩
      · cases e1; cases f1; exact ⟨b, by simp⟩
      · simp at g g'; omega
      · simp at g g'; omega
      · obtain ⟨-, ⟨⟩⟩ := List.append_inj' ((List.cons.inj e1).2.trans (List.cons.inj f1).2.symm)
          (by simp [e, f])
        exact ⟨b, by simp⟩
  linkBad := by
    rintro D (⟨f, a, pay⟩ | z) l c V o hz hV
    swap; · simp at hz
    obtain rfl : T.lvl a = l := by simpa using hz
    obtain ⟨V', v1, v2⟩ := Tr.step_class_size (o.1 f) hV a pay
    refine ⟨V', Tr.cls_mono (hn _ _) v1, ?_⟩
    rintro y ρ ⟨ak, l0, d, l', e, c, b⟩
    rw [List.cons_append, sel] at b
    split_ifs at b with g
    swap; · exact .inl ⟨ak, l0, d, l', e, c.short, b⟩
    subst g
    exact (Tr.undo_link v2 y (Γ.root d l0)).imp (fun h => ⟨ak, l0, d, l', e, c.short, by rwa [← h]⟩) fun h =>
      ⟨⟨a, pay, ak, l0, d, rfl, e, c.short.suffix, h.1⟩, ak, l0, d, l', e, c.short,
        Γ.mono _ _ _ _ h.2.1 h.2.2 b⟩
  attProb := by
    rintro D (⟨f, a, pay⟩ | z) l ρ o hz
    swap; · simp at hz
    obtain rfl : T.lvl a = l := by simpa using hz
    obtain ⟨B, b1, b2⟩ := Γ.reach D0 o f a pay ρ
    refine (Pr_ex B (fun b y => T.lab a y = b) (fun y h => ⟨_, b2 y h, rfl⟩) fun b _ => Γ.hq a b).trans ?_
    have := Γ.q0 (T.lvl a)
    gcongr

lemma empty_cls : ∅ ∈ T.cls (0, 0) := by simp [Tr.cls]

/-- **Theorem 9** for any protocol, with lazy sampling. G groups the levels in the recursion for the thresholds. -/
theorem list_binding {G : Type} [Fintype G] (nxl hn) (grp : Fin T.h → G)
    (nxg : G → ℕ × ℕ → ℕ × ℕ) (hg : ∀ l c, nxl l c ≤ nxg (grp l) c) (s0 s1 : ℕ × ℕ → ℕ)
    {δ p a : ℝ} {Q : ℕ} (J : ℕ) (p0 : 0 ≤ p) (hp : ∀ l : Fin T.h, T.kk (l + 1) T.h * Γ.q l ≤ p)
    (hc : ∀ l, (Γ.sys D0 nxl hn).Cert nxg s0 s1 δ p Q J (nxl l (0, 0))) (a1 : Γ.ε (0, 0) ≤ a)
    (a2 : ∀ l : Fin T.h, T.kk (l + 1) T.h * Γ.q l * Sys.K nxg s0 s1 J (nxl l (0, 0)) ≤ a) (A : Log → In) :
    Ex (step A) Q (fun D => χ ((T.Spread (D ++ D0) ∧ NoLong D) ∧ ∃ ρ, Γ.bad D0 D ρ ∅)) [] ≤
      Q * a + Q.choose (J + 2) * p ^ (J + 1) + T.h * (Sys.φ (Fintype.card G) J * δ) := by
  have c := (Γ.sys D0 nxl hn).core grp nxg s0 s1 A J (fun l => mul_nonneg (Nat.cast_nonneg _) (Γ.q0 l)) p0 hp
    Γ.ε0 (fun l c => Tr.cls_mono (hg l c)) empty_cls hc a1 a2
  rwa [Fintype.card_fin] at c
end Proto

/-- transport to a uniformly random function on any finite input set with an injective parser -/
theorem real {I I' : Type} [Fintype I] [DecidableEq I] [Nonempty I] (dec : I → I') (hd : Function.Injective dec)
    (f : List (I' × Y) → ℝ) (n : ℕ) (β : ℝ) (h : ∀ A', Ex (step A') n f [] ≤ β) (A : List (I × Y) → I) :
    𝔼 H : I → Y, f ((run A H n []).map (Prod.map dec id)) ≤ β := by
  obtain ⟨inv, hi⟩ := hd.hasLeftInverse
  refine le_trans (le_of_eq ?_) (h fun D => dec (A (D.map (Prod.map inv id))))
  rw [lazy A fun D => f (D.map (Prod.map dec id)), ← List.map_nil (f := Prod.map dec (id : Y → Y))]
  clear h
  generalize ([] : List (I × Y)) = D
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    rw [Ex_first, Ex_first]
    refine expect_congr rfl fun y _ => (ih _).trans ?_
    congr 1
    have e : (D.map (Prod.map dec id)).map (Prod.map inv id) = D := by
      simp [Prod.map_comp_map, hi.comp_eq_id]
    have e2 : (∃ y', (dec (A D), y') ∈ D.map (Prod.map dec id)) ↔ ∃ y', (A D, y') ∈ D := by
      simp [hd.eq_iff]
    unfold step
    beta_reduce
    rw [e]
    by_cases q : ∃ y', (A D, y') ∈ D
    · rw [if_pos q, if_pos (e2.2 q)]
    · rw [if_neg q, if_neg (mt e2.1 q)]; rfl
#print axioms Proto.list_binding
#print axioms triple
#print axioms long
#print axioms real
end OracleChains
