import Walking.Minicrypt.HeavyQueries.TimedGame
/-! Splits the execution of a two-party oracle protocol into time steps with at most one query each. Proves that every
protocol with bounded query counts can be presented as such a timed game, with the same transcript, keys and query
bounds. -/
namespace QueryModel
open Classical
variable {Q A M K RA RB : Type}

/-- H'' agrees with H on the queries of a log. -/
def Agr (H'' H : Q → A) (l : List (Q × A)) : Prop := ∀ p, p ∈ l → H'' p.1 = H p.1

theorem Agr.left {H'' H : Q → A} {l l' : List (Q × A)} (h : Agr H'' H (l ++ l')) : Agr H'' H l :=
  fun p hp => h p (List.mem_append_left _ hp)
theorem Agr.right {H'' H : Q → A} {l l' : List (Q × A)} (h : Agr H'' H (l ++ l')) : Agr H'' H l' :=
  fun p hp => h p (List.mem_append_right _ hp)

theorem QueryTree.full {α : Type} (H'' H : Q → A) (t : QueryTree Q A α) (h : Agr H'' H (t.log H)) :
    t.log H'' = t.log H ∧ t.run H'' = t.run H := by
  induction t with
  | ret x => exact ⟨rfl, rfl⟩
  | ask q k ih =>
    have e : H'' q = H q := h (q, H q) (by simp [QueryTree.log])
    have := ih (H q) (fun p hp => h p (by simp [QueryTree.log, hp]))
    simp [QueryTree.log, QueryTree.run, e, this.1, this.2]

theorem QueryTree.part {α : Type} (H'' H : Q → A) (t : QueryTree Q A α) (j : Nat)
    (h : Agr H'' H ((t.log H).take j)) :
    (t.log H'').take j = (t.log H).take j ∧
      ((t.log H'')[j]?).map Prod.fst = ((t.log H)[j]?).map Prod.fst := by
  induction t generalizing j with
  | ret x => exact ⟨rfl, rfl⟩
  | ask q k ih =>
    cases j with
    | zero => simp [QueryTree.log]
    | succ j =>
      have e : H'' q = H q := h (q, H q) (by simp [QueryTree.log])
      have := ih (H q) j (fun p hp => h p (by simp [QueryTree.log, hp]))
      simp only [QueryTree.log, e, List.take_succ_cons, List.getElem?_cons_succ, this.1, this.2, and_self]

/-- (phase, step inside the phase) at time t, with W steps per phase. -/
def clock (W : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | t + 1 => if (clock W t).2 + 1 < W then ((clock W t).1, (clock W t).2 + 1)
      else ((clock W t).1 + 1, 0)

theorem clock_add (W s i : Nat) (h : clock W s = (i, 0)) (j : Nat) (hj : j < W) :
    clock W (s + j) = (i, j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have := ih (by omega)
    show clock W ((s + j) + 1) = _
    simp [clock, this, hj]

theorem clock_mul (W : Nat) (i : Nat) : clock (W + 1) (i * (W + 1)) = (i, 0) := by
  induction i with
  | zero => simp [clock]
  | succ i ih =>
    have := clock_add (W + 1) _ i ih W (by omega)
    have e : (i + 1) * (W + 1) = (i * (W + 1) + W) + 1 := by rw [Nat.succ_mul]; omega
    rw [e]
    simp [clock, this]

namespace Protocol
variable (P : Protocol Q A M K RA RB)

theorem msgs_length (a : RA) (b : RB) (H : Q → A) (i : Nat) : (P.state a b H i).msgs.length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [state]; split <;> simp [ih]

theorem msgs_take (a : RA) (b : RB) (H : Q → A) (i k : Nat) :
    (P.state a b H (i + k)).msgs.take i = (P.state a b H i).msgs := by
  induction k with
  | zero => exact List.take_of_length_le (by simp [msgs_length])
  | succ k ih =>
    have hl := P.msgs_length a b H (i + k)
    show (P.state a b H ((i + k) + 1)).msgs.take i = _
    simp only [state]
    split <;> (simp only []; rw [List.take_append_of_le_length (by omega), ih])

theorem tr_take_le (a : RA) (b : RB) (H : Q → A) {i : Nat} (h : i ≤ P.rounds) :
    (P.transcript a b H).take i = (P.state a b H i).msgs := by
  have := P.msgs_take a b H i (P.rounds - i)
  rwa [show i + (P.rounds - i) = P.rounds by omega] at this

theorem tr_take_ge (a : RA) (b : RB) (H : Q → A) {i : Nat} (h : P.rounds ≤ i) :
    (P.transcript a b H).take i = (P.state a b H P.rounds).msgs :=
  List.take_of_length_le (by
    show (P.state a b H P.rounds).msgs.length ≤ i
    rw [msgs_length]; exact h)

theorem state_glue (a a' : RA) (b b' : RB) (H H' H'' : Q → A) (i : Nat)
    (hm : (P.state a b H i).msgs = (P.state a' b' H' i).msgs)
    (h1 : Agr H'' H (P.state a b H i).logA) (h2 : Agr H'' H' (P.state a' b' H' i).logB) :
    P.state a b' H'' i
      = ⟨(P.state a b H i).msgs, (P.state a b H i).logA, (P.state a' b' H' i).logB⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases e : i % 2 = 0
    · simp only [state, e, ite_true] at hm h1 h2 ⊢
      have hm' := (List.append_inj' hm rfl).1
      rw [ih hm' h1.left h2]
      have := QueryTree.full H'' H _ h1.right
      simp only [this.1, this.2]
    · simp only [state, e, ite_false] at hm h1 h2 ⊢
      have hm' := List.append_inj' hm rfl
      rw [ih hm'.1 h1 h2.left]
      have := QueryTree.full H'' H' _ h2.right
      rw [hm]
      simp only [hm'.1, this.1, this.2]

def LA (a : RA) (b : RB) (H : Q → A) (i : Nat) : List (Q × A) :=
  if i ≤ P.rounds then (P.state a b H i).logA else (P.final a b H).logA ++ (P.outA a b H).log H

def LB (a : RA) (b : RB) (H : Q → A) (i : Nat) : List (Q × A) :=
  if i ≤ P.rounds then (P.state a b H i).logB
  else if i = P.rounds + 1 then (P.final a b H).logB
  else (P.final a b H).logB ++ (P.outB a b H).log H

def curA (a : RA) (b : RB) (H : Q → A) (i : Nat) : List (Q × A) :=
  if i < P.rounds then
    (if i % 2 = 0 then (P.alice.speak a (P.state a b H i).msgs (P.state a b H i).logA).log H else [])
  else if i = P.rounds then (P.outA a b H).log H else []

def curB (a : RA) (b : RB) (H : Q → A) (i : Nat) : List (Q × A) :=
  if i < P.rounds then
    (if i % 2 = 0 then [] else (P.bob.speak b (P.state a b H i).msgs (P.state a b H i).logB).log H)
  else if i = P.rounds + 1 then (P.outB a b H).log H else []

theorem LA_succ (a : RA) (b : RB) (H : Q → A) (i : Nat) :
    P.LA a b H (i + 1) = P.LA a b H i ++ P.curA a b H i := by
  unfold LA curA
  by_cases h1 : i < P.rounds
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h1]
    simp only [state]; split <;> simp
  · by_cases h2 : i = P.rounds
    · subst h2; simp [final]; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2]; simp

theorem LB_succ (a : RA) (b : RB) (H : Q → A) (i : Nat) :
    P.LB a b H (i + 1) = P.LB a b H i ++ P.curB a b H i := by
  unfold LB curB
  by_cases h1 : i < P.rounds
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h1]
    simp only [state]; split <;> simp
  · by_cases h2 : i = P.rounds
    · subst h2; simp [final]; omega
    · by_cases h3 : i = P.rounds + 1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3, ite_eq_right h1, ite_eq_left h3]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h3, ite_eq_right h1,
          ite_eq_right h3]; simp

theorem LA_mono (a : RA) (b : RB) (H : Q → A) (i k : Nat) :
    (P.LA a b H i).length ≤ (P.LA a b H (i + k)).length := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [← Nat.add_assoc, LA_succ, List.length_append]; omega

theorem LB_mono (a : RA) (b : RB) (H : Q → A) (i k : Nat) :
    (P.LB a b H i).length ≤ (P.LB a b H (i + k)).length := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [← Nat.add_assoc, LB_succ, List.length_append]; omega

theorem LA_len (a : RA) (b : RB) (H : Q → A) (i : Nat) :
    (P.LA a b H i).length ≤ P.costA a b H := by
  have := P.LA_mono a b H i (P.rounds + 2)
  rw [show P.LA a b H (i + (P.rounds + 2)) = _ from ite_eq_right (by omega)] at this
  exact this

theorem LB_len (a : RA) (b : RB) (H : Q → A) (i : Nat) :
    (P.LB a b H i).length ≤ P.costB a b H := by
  have := P.LB_mono a b H i (P.rounds + 2)
  rw [show P.LB a b H (i + (P.rounds + 2)) = _ from
    (ite_eq_right (by omega)).trans (ite_eq_right (by omega))] at this
  exact this

theorem cur_one (a : RA) (b : RB) (H : Q → A) (i : Nat) :
    P.curA a b H i = [] ∨ P.curB a b H i = [] := by
  unfold curA curB
  by_cases h1 : i < P.rounds
  · by_cases e : i % 2 = 0 <;> simp [h1, e]
  · by_cases h2 : i = P.rounds
    · right; rw [ite_eq_right h1, ite_eq_right (by omega)]
    · left; rw [ite_eq_right h1, ite_eq_right h2]

theorem phase_glue (a a' : RA) (b b' : RB) (H H' H'' : Q → A) (i j : Nat)
    (hm : (P.transcript a b H).take i = (P.transcript a' b' H').take i)
    (h1 : Agr H'' H (P.LA a b H i ++ (P.curA a b H i).take j))
    (h2 : Agr H'' H' (P.LB a' b' H' i ++ (P.curB a' b' H' i).take j)) :
    (P.transcript a b' H'').take i = (P.transcript a b H).take i ∧
    P.LA a b' H'' i = P.LA a b H i ∧ P.LB a b' H'' i = P.LB a' b' H' i ∧
    ((P.curA a b' H'' i).take j = (P.curA a b H i).take j ∧
      ((P.curA a b' H'' i)[j]?).map Prod.fst = ((P.curA a b H i)[j]?).map Prod.fst) ∧
    ((P.curB a b' H'' i).take j = (P.curB a' b' H' i).take j ∧
      ((P.curB a b' H'' i)[j]?).map Prod.fst = ((P.curB a' b' H' i)[j]?).map Prod.fst) ∧
    (i = P.rounds + 2 → P.keyA a b' H'' = P.keyA a b H ∧ P.keyB a b' H'' = P.keyB a' b' H') := by
  by_cases hi : i < P.rounds
  · have hle : i ≤ P.rounds := by omega
    rw [P.tr_take_le _ _ _ hle, P.tr_take_le _ _ _ hle] at hm
    rw [P.tr_take_le _ _ _ hle, P.tr_take_le _ _ _ hle]
    simp only [LA, LB, curA, curB, hi, hle, ite_true] at h1 h2 ⊢
    have g := P.state_glue a a' b b' H H' H'' i hm h1.left h2.left
    rw [g]
    refine ⟨rfl, rfl, rfl, ?_, ?_, fun e => by omega⟩
    · by_cases e : i % 2 = 0
      · simp only [e, ite_true] at h1 ⊢; exact QueryTree.part H'' H _ j h1.right
      · simp [e]
    · by_cases e : i % 2 = 0
      · simp [e]
      · simp only [e, ite_false] at h2 ⊢; rw [hm]; exact QueryTree.part H'' H' _ j h2.right
  · have hge : P.rounds ≤ i := by omega
    rw [P.tr_take_ge _ _ _ hge, P.tr_take_ge _ _ _ hge] at hm
    rw [P.tr_take_ge _ _ _ hge, P.tr_take_ge _ _ _ hge]
    have a1 : Agr H'' H (P.state a b H P.rounds).logA := by
      have := h1.left
      unfold LA at this
      split at this
      · have e : i = P.rounds := by omega
        subst e; exact this
      · exact this.left
    have a2 : Agr H'' H' (P.state a' b' H' P.rounds).logB := by
      have := h2.left
      unfold LB at this
      split at this
      · have e : i = P.rounds := by omega
        subst e; exact this
      · split at this
        · exact this
        · exact this.left
    have g := P.state_glue a a' b b' H H' H'' _ hm a1 a2
    have fa : (P.final a b' H'').logA = (P.final a b H).logA := by unfold final; rw [g]
    have fb : (P.final a b' H'').logB = (P.final a' b' H').logB := by unfold final; rw [g]
    have oa : P.outA a b' H'' = P.outA a b H := by unfold outA final; rw [g]
    have ob : P.outB a b' H'' = P.outB a' b' H' := by unfold outB final; rw [g, hm]
    refine ⟨by rw [g], ?_⟩
    by_cases e0 : i = P.rounds
    · subst e0
      simp only [LA, LB, curA, curB, Nat.le_refl, Nat.lt_irrefl, ite_true, ite_false, oa] at h1 h2 ⊢
      refine ⟨fa, fb, QueryTree.part H'' H _ j h1.right, ?_, fun e => by omega⟩
      simp
    · have n1 : ¬ i ≤ P.rounds := by omega
      simp only [LA, curA, n1, hi, e0, ite_false] at h1
      have fA := QueryTree.full H'' H _ h1.left.right
      by_cases e1 : i = P.rounds + 1
      · simp only [LB, curB, n1, hi, ite_false, ite_eq_left e1] at h2
        simp only [LA, LB, curA, curB, n1, hi, e0, ite_false, ite_eq_left e1, oa, ob, fa, fb, fA.1]
        exact ⟨trivial, trivial, ⟨trivial, trivial⟩, QueryTree.part H'' H' _ j h2.right, fun e => by omega⟩
      · simp only [LB, curB, n1, hi, ite_false, e1] at h2
        have fB := QueryTree.full H'' H' _ h2.left.right
        simp only [LA, LB, curA, curB, n1, hi, e0, ite_false, e1, oa, ob, fa, fb, fA.1, fB.1,
          keyA, keyB, fA.2, fB.2]
        simp

end Protocol

theorem step_lemma (W : Nat) (L cur : Nat → List (Q × A)) (hs : ∀ i, L (i + 1) = L i ++ cur i)
    (hl : ∀ i, (L i).length ≤ W) (t : Nat) :
    (L (clock W (t + 1)).1 ++ (cur (clock W (t + 1)).1).take (clock W (t + 1)).2).map Prod.fst
      = (L (clock W t).1 ++ (cur (clock W t).1).take (clock W t).2).map Prod.fst
        ++ (((cur (clock W t).1)[(clock W t).2]?).map Prod.fst).toList := by
  have key : ∀ (l : List (Q × A)) (j : Nat),
      (l.take (j + 1)).map Prod.fst = (l.take j).map Prod.fst ++ ((l[j]?).map Prod.fst).toList := by
    intro l j
    rw [List.take_add_one, List.map_append]
    cases l[j]? <;> rfl
  simp only [clock]
  split
  · simp only [List.map_append, key, List.append_assoc]
  · have := hl ((clock W t).1 + 1)
    rw [hs, List.length_append] at this
    simp only [hs, List.take_zero, List.append_nil, List.map_append, List.append_assoc, ← key]
    rw [List.take_of_length_le (by omega)]

theorem len_lemma (L cur : Nat → List (Q × A)) (hs : ∀ i, L (i + 1) = L i ++ cur i) (n : Nat)
    (hl : ∀ i, (L i).length ≤ n) (i j : Nat) :
    ((L i ++ (cur i).take j).map Prod.fst).length ≤ n := by
  have := hl (i + 1)
  rw [hs, List.length_append] at this
  simp only [List.length_map, List.length_append, List.length_take]
  omega

theorem Protocol.exists_game (P : Protocol Q A M K RA RB) (nA nB : Nat)
    (hA : ∀ a b H, P.costA a b H ≤ nA) (hB : ∀ a b H, P.costB a b H ≤ nB) :
    ∃ G : Game Q A RA RB (List M) K nA nB,
      (∀ ω, G.tr ω = P.transcript ω.1 ω.2.1 ω.2.2) ∧
      (∀ ω, G.sA ω = P.keyA ω.1 ω.2.1 ω.2.2) ∧ (∀ ω, G.sB ω = P.keyB ω.1 ω.2.1 ω.2.2) := by
  have lA : ∀ a b H i, (P.LA a b H i).length ≤ nA :=
    fun a b H i => Nat.le_trans (P.LA_len a b H i) (hA a b H)
  have lB : ∀ a b H i, (P.LB a b H i).length ≤ nB :=
    fun a b H i => Nat.le_trans (P.LB_len a b H i) (hB a b H)
  let W := nA + nB + 1
  refine ⟨{
    T := (P.rounds + 2) * W
    tr := fun ω => P.transcript ω.1 ω.2.1 ω.2.2
    pub := fun t x => x.take (clock W t).1
    pub_refine := ?_
    pub_zero := fun x y => by simp [clock]
    qa := fun t ω => (P.LA ω.1 ω.2.1 ω.2.2 (clock W t).1
      ++ (P.curA ω.1 ω.2.1 ω.2.2 (clock W t).1).take (clock W t).2).map Prod.fst
    qb := fun t ω => (P.LB ω.1 ω.2.1 ω.2.2 (clock W t).1
      ++ (P.curB ω.1 ω.2.1 ω.2.2 (clock W t).1).take (clock W t).2).map Prod.fst
    na := fun t ω => ((P.curA ω.1 ω.2.1 ω.2.2 (clock W t).1)[(clock W t).2]?).map Prod.fst
    nb := fun t ω => ((P.curB ω.1 ω.2.1 ω.2.2 (clock W t).1)[(clock W t).2]?).map Prod.fst
    sA := fun ω => P.keyA ω.1 ω.2.1 ω.2.2
    sB := fun ω => P.keyB ω.1 ω.2.1 ω.2.2
    qa_zero := fun ω => by simp [clock, Protocol.LA, Protocol.state]
    qb_zero := fun ω => by simp [clock, Protocol.LB, Protocol.state]
    qa_succ := fun t ω _ => step_lemma W _ _ (P.LA_succ _ _ _)
      (fun i => Nat.le_trans (lA _ _ _ i) (by omega)) t
    qb_succ := fun t ω _ => step_lemma W _ _ (P.LB_succ _ _ _)
      (fun i => Nat.le_trans (lB _ _ _ i) (by omega)) t
    one_asks := fun t ω _ => by
      rcases P.cur_one ω.1 ω.2.1 ω.2.2 (clock W t).1 with h | h
      · left; simp [h]
      · right; simp [h]
    qa_len := fun t ω _ => len_lemma _ _ (P.LA_succ _ _ _) nA (lA _ _ _) _ _
    qb_len := fun t ω _ => len_lemma _ _ (P.LB_succ _ _ _) nB (lB _ _ _) _ _
    glue := ?_ }, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · intro t x y h
    have hle : (clock W t).1 ≤ (clock W (t + 1)).1 := by
      simp only [clock]; split <;> simp
    have := congrArg (List.take (clock W t).1) h
    simpa only [List.take_take, Nat.min_eq_left hle] using this
  · intro t ω ω' H _ hm h1 h2
    have g := P.phase_glue ω.1 ω'.1 ω.2.1 ω'.2.1 ω.2.2 ω'.2.2 H (clock W t).1 (clock W t).2 hm
      (fun p hp => h1 p.1 (List.mem_map.2 ⟨p, hp, rfl⟩))
      (fun p hp => h2 p.1 (List.mem_map.2 ⟨p, hp, rfl⟩))
    obtain ⟨g1, g2, g3, ⟨g4, g5⟩, ⟨g6, g7⟩, g8⟩ := g
    refine ⟨g1, ?_, ?_, fun _ => ⟨g5, g7⟩, fun e => g8 ?_⟩
    · simp only [g2, g4]
    · simp only [g3, g6]
    · rw [e]; exact congrArg Prod.fst (clock_mul (nA + nB) (P.rounds + 2))

end QueryModel
