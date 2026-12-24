import Mathlib
open Finset Polynomial
namespace QueryDatabase
inductive DT (Y X : Type*) where
  | leaf : DT Y X
  | query : Y → (X → DT Y X) → DT Y X

def DT.depthLE {Y X : Type*} : DT Y X → ℕ → Prop
  | .leaf, _ => True
  | .query _ _, 0 => False
  | .query _ k, n + 1 => ∀ x, (k x).depthLE n

variable {Y X : Type*} [DecidableEq Y]

/-- Final query log of the run against the true function G, starting from log D. -/
def DT.log (G : Y → X) : DT Y X → (Y → Option X) → (Y → Option X)
  | .leaf, D => D
  | .query y k, D => (k (G y)).log G (Function.update D y (some (G y)))

variable [Fintype Y] [Fintype X]

def cell : Option X → Finset X
  | none => univ
  | some x => {x}

def size (D : Y → Option X) : ℕ := (univ.filter fun y => (D y).isSome).card

omit [Fintype X] in
theorem size_update (D : Y → Option X) (y : Y) (x : X) : size (Function.update D y (some x)) ≤ size D + 1 := by
  unfold size
  refine le_trans (card_le_card ?_) (card_insert_le y _)
  intro z hz
  by_cases h : z = y
  · simp [h]
  · rw [mem_filter, Function.update_of_ne h] at hz
    exact mem_insert_of_mem (mem_filter.mpr hz)

open Classical in
theorem db_aux (P : (Y → Option X) → Prop) (d : ℝ) (hd : 0 ≤ d) (Q : ℕ)
    (hcap : ∀ D y, size D < Q → ¬ P D → D y = none →
      ((univ.filter fun x => P (Function.update D y (some x))).card : ℝ) ≤ d * Fintype.card X)
    (t : DT Y X) : ∀ (n : ℕ) (D : Y → Option X), t.depthLE n → size D + n ≤ Q → ¬ P D →
      (((Fintype.piFinset fun y => cell (D y)).filter fun G => P (t.log G D)).card : ℝ)
        ≤ n * d * (Fintype.piFinset fun y => cell (D y)).card := by
  induction t with
  | leaf =>
    intro n D _ _ hP
    rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero]
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (Nat.cast_nonneg _)
    · exact fun G _ hG => hP hG
  | query y k ih =>
    intro n D hQ hs hPD
    cases n with
    | zero => exact absurd hQ (by simp [DT.depthLE])
    | succ n =>
      obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ∏ z ∈ univ.erase y, (cell (D z)).card := ⟨_, rfl⟩
      have hup : ∀ x, (Fintype.piFinset fun z => cell (Function.update D y (some x) z)).card = R := by
        intro x
        rw [hR, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ y)]
        rw [Function.update_self, cell, card_singleton, one_mul]
        apply prod_congr rfl
        intro z hz
        rw [Function.update_of_ne (ne_of_mem_erase hz)]
      have htot : (Fintype.piFinset fun y => cell (D y)).card = (cell (D y)).card * R := by
        rw [hR, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ y)]
      have hA : (((cell (D y)).filter fun x => P (Function.update D y (some x))).card : ℝ)
          ≤ d * (cell (D y)).card := by
        cases h : D y with
        | none => exact hcap D y (by omega) hPD h
        | some x0 =>
          rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero]
          · exact mul_nonneg hd (Nat.cast_nonneg _)
          · intro x hx
            rw [cell, mem_singleton] at hx
            rw [hx, ← h, Function.update_eq_self]; exact hPD
      let E : X → Finset (Y → X) := fun x =>
        (Fintype.piFinset fun z => cell (Function.update D y (some x) z)).filter
            fun G => P ((k x).log G (Function.update D y (some x)))
      have hsub : ((Fintype.piFinset fun y => cell (D y)).filter fun G => P ((DT.query y k).log G D)) ⊆
          (cell (D y)).biUnion E := by
        intro G hG
        rw [mem_filter, Fintype.mem_piFinset] at hG
        refine mem_biUnion.mpr ⟨G y, hG.1 y, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun z => ?_, hG.2⟩⟩
        by_cases hz : z = y
        · subst hz; simp [cell]
        · rw [Function.update_of_ne hz]; exact hG.1 z
      have hnn : (0 : ℝ) ≤ n * d * R :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (Nat.cast_nonneg _)
      have hx : ∀ x, ((E x).card : ℝ)
            ≤ (if P (Function.update D y (some x)) then (R : ℝ) else 0) + n * d * R := by
        intro x
        by_cases hb : P (Function.update D y (some x))
        · have h1 : (E x).card ≤ R := (card_filter_le _ _).trans (hup x).le
          have h2 : ((E x).card : ℝ) ≤ R := by exact_mod_cast h1
          simp only [hb, ite_true]
          linarith
        · simp only [hb, ite_false, zero_add]
          have := ih x n _ (hQ x) (by have := size_update D y x; omega) hb
          rw [hup] at this
          exact this
      calc _ ≤ (((cell (D y)).biUnion E).card : ℝ) := by exact_mod_cast card_le_card hsub
        _ ≤ ∑ x ∈ cell (D y), ((E x).card : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ x ∈ cell (D y), ((if P (Function.update D y (some x)) then (R : ℝ) else 0) + n * d * R) :=
            sum_le_sum fun x _ => hx x
        _ = ((cell (D y)).filter fun x => P (Function.update D y (some x))).card * R
              + (cell (D y)).card * (n * d * R) := by
            rw [sum_add_distrib, ← sum_filter]; simp
        _ ≤ d * (cell (D y)).card * R + (cell (D y)).card * (n * d * R) := by
            have := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) R)
            linarith
        _ = _ := by rw [htot]; push_cast; ring

open Classical in
/-- Classical database lemma: if one fresh answer moves a log of size < Q into P with probability ≤ d, the final
log of any Q-query algorithm against a uniformly random function is in P with probability ≤ Q d. -/
theorem db_lemma (P : (Y → Option X) → Prop) (d : ℝ) (hd : 0 ≤ d) (Q : ℕ) (h0 : ¬ P fun _ => none)
    (hcap : ∀ D y, size D < Q → ¬ P D → D y = none →
      ((univ.filter fun x => P (Function.update D y (some x))).card : ℝ) ≤ d * Fintype.card X)
    (t : DT Y X) (hQ : t.depthLE Q) :
    ((univ.filter fun G : Y → X => P (t.log G fun _ => none)).card : ℝ) ≤ Q * d * Fintype.card (Y → X) := by
  have := db_aux P d hd Q hcap t Q (fun _ => none) hQ (by simp [size]) h0
  simp only [cell, Fintype.piFinset_univ, card_univ] at this
  convert this

section CommitChallenge
variable {S Gp Dig I : Type*} [Fintype S] [Fintype Gp] [Fintype I] [DecidableEq S] [DecidableEq Gp]

/-- One tagged oracle on S ⊕ Gp: commitment points s (digest part dig) and challenge points g with digest fields. -/
def Coll (dig : X → Dig) (D : S ⊕ Gp → Option X) : Prop :=
  ∃ s s' x x', s ≠ s' ∧ D (.inl s) = some x ∧ D (.inl s') = some x' ∧ dig x = dig x'

def Opens (dig : X → Dig) (fld : Gp → I → Dig) (D : S ⊕ Gp → Option X) (g : Gp) (o : I → S × X) : Prop :=
  ∀ i, D (.inl (o i).1) = some (o i).2 ∧ dig (o i).2 = fld g i

def Sol (dig : X → Dig) (fld : Gp → I → Dig) (Bad : (I → S × X) → Gp → X → Prop)
    (D : S ⊕ Gp → Option X) : Prop :=
  ∃ g x o, D (.inr g) = some x ∧ Opens dig fld D g o ∧ Bad o g x

open Classical in
/-- The probability that one fresh answer creates Coll ∨ Sol. This is the classical quantity that enters the
compressed-oracle bounds of Chung, Fehr, Huang and Liao (ePrint 2020/1305). -/
theorem capacity (dig : X → Dig) (fld : Gp → I → Dig) (Bad : (I → S × X) → Gp → X → Prop) (eta del : ℝ)
    (he : 0 ≤ eta) (hd : 0 ≤ del)
    (hdig : ∀ c, ((univ.filter fun x => dig x = c).card : ℝ) ≤ eta * Fintype.card X)
    (hbad : ∀ o g, ((univ.filter (Bad o g)).card : ℝ) ≤ del * Fintype.card X)
    (Q : ℕ) (D : S ⊕ Gp → Option X) (y : S ⊕ Gp) (hs : size D ≤ Q)
    (hP : ¬ (Coll dig D ∨ Sol dig fld Bad D)) (hy : D y = none) :
    ((univ.filter fun x => Coll dig (Function.update D y (some x)) ∨
        Sol dig fld Bad (Function.update D y (some x))).card : ℝ)
      ≤ max del (Q * (max 1 (Fintype.card I) : ℕ) * eta) * Fintype.card X := by
  rw [not_or] at hP
  have hX : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
  cases y with
  | inr g =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
    have hl : ∀ x s, Function.update D (.inr g) (some x) (.inl s) = D (.inl s) :=
      fun x s => Function.update_of_ne (by simp) _ _
    have key : ∀ x, (Coll dig (Function.update D (.inr g) (some x)) ∨
        Sol dig fld Bad (Function.update D (.inr g) (some x))) → ∃ o, Opens dig fld D g o ∧ Bad o g x := by
      rintro x (h | ⟨g', x', o, h1, h2, h3⟩)
      · exact absurd (by simpa only [Coll, hl] using h) hP.1
      · have h2' : Opens dig fld D g' o := by simpa only [Opens, hl] using h2
        by_cases hg : g' = g
        · subst hg
          rw [Function.update_self] at h1
          cases h1
          exact ⟨o, h2', h3⟩
        · rw [Function.update_of_ne (by simpa using hg)] at h1
          exact absurd ⟨g', x', o, h1, h2', h3⟩ hP.2
    by_cases hex : ∃ o, Opens dig fld D g o
    · obtain ⟨o, ho⟩ := hex
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hbad o g)
      intro x hx
      obtain ⟨o', ho', hb⟩ := key x (mem_filter.mp hx).2
      have : o' = o := by
        funext i
        have e : (o' i).1 = (o i).1 := by
          by_contra hne
          exact hP.1 ⟨_, _, _, _, hne, (ho' i).1, (ho i).1, (ho' i).2.trans (ho i).2.symm⟩
        have e2 := (ho' i).1
        rw [e, (ho i).1] at e2
        exact Prod.ext e (Option.some.inj e2).symm
      exact mem_filter.mpr ⟨mem_univ _, this ▸ hb⟩
    · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero]
      · exact mul_nonneg hd hX
      · intro x _ hx
        obtain ⟨o, ho, _⟩ := key x hx
        exact hex ⟨o, ho⟩
  | inl s =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hX)
    let tg : S ⊕ Gp → Finset Dig := fun z => match z with
      | .inl s' => (D (.inl s')).toFinset.image dig
      | .inr g => univ.image (fld g)
    let Tg := (univ.filter fun z => (D z).isSome).biUnion tg
    have hT : Tg.card ≤ Q * max 1 (Fintype.card I) := by
      refine (card_biUnion_le_card_mul _ _ (max 1 (Fintype.card I)) ?_).trans (Nat.mul_le_mul_right _ hs)
      rintro (s' | g) _
      · refine card_image_le.trans (le_trans ?_ (le_max_left _ _))
        cases D (.inl s') <;> simp
      · exact card_image_le.trans (le_max_right _ _)
    have hin : ∀ s' x', D (.inl s') = some x' → dig x' ∈ Tg := by
      intro s' x' h
      refine mem_biUnion.mpr ⟨.inl s', by simp [h], ?_⟩
      simp [tg, h]
    have hne : ∀ x s', s' ≠ s → Function.update D (.inl s) (some x) (.inl s') = D (.inl s') :=
      fun x s' h => Function.update_of_ne (by simpa using h) _ _
    have hsub : (univ.filter fun x => Coll dig (Function.update D (.inl s) (some x)) ∨
        Sol dig fld Bad (Function.update D (.inl s) (some x))) ⊆
        Tg.biUnion fun c => univ.filter fun x => dig x = c := by
      intro x hx
      refine mem_biUnion.mpr ⟨dig x, ?_, by simp⟩
      rcases (mem_filter.mp hx).2 with ⟨a, a', u, u', hn, h1, h2, h3⟩ | ⟨g, x', o, h1, h2, h3⟩
      · by_cases ha : a = s
        · subst ha
          rw [Function.update_self] at h1
          cases h1
          rw [hne _ _ hn.symm] at h2
          exact h3 ▸ hin _ _ h2
        · rw [hne _ _ ha] at h1
          by_cases ha' : a' = s
          · subst ha'
            rw [Function.update_self] at h2
            cases h2
            exact h3 ▸ hin _ _ h1
          · rw [hne _ _ ha'] at h2
            exact absurd ⟨a, a', u, u', hn, h1, h2, h3⟩ hP.1
      · rw [Function.update_of_ne (by simp)] at h1
        by_cases hu : ∃ i, (o i).1 = s
        · obtain ⟨i, hi⟩ := hu
          have h4 := h2 i
          rw [hi, Function.update_self] at h4
          have h5 : x = (o i).2 := Option.some.inj h4.1
          refine mem_biUnion.mpr ⟨.inr g, by simp [h1], ?_⟩
          exact mem_image.mpr ⟨i, mem_univ _, by rw [h5, h4.2]⟩
        · refine absurd ⟨g, x', o, h1, fun i => ?_, h3⟩ hP.2
          have h4 := h2 i
          rwa [hne _ _ (fun h => hu ⟨i, h⟩)] at h4
    calc _ ≤ ((Tg.biUnion fun c => univ.filter fun x => dig x = c).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ c ∈ Tg, ((univ.filter fun x => dig x = c).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _c ∈ Tg, eta * Fintype.card X := sum_le_sum fun c _ => hdig c
      _ = Tg.card * (eta * Fintype.card X) := by simp
      _ ≤ ((Q * max 1 (Fintype.card I) : ℕ) : ℝ) * (eta * Fintype.card X) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) (mul_nonneg he hX)
      _ = _ := by rw [Nat.cast_mul]; ring

open Classical in
/-- Classical ROM, end to end for one commitment layer: the log of any Q-query algorithm contains
a digest collision or a puzzle solution with probability ≤ Q max(del, Q max(1,|I|) eta). -/
theorem commit_challenge_rom (dig : X → Dig) (fld : Gp → I → Dig) (Bad : (I → S × X) → Gp → X → Prop)
    (eta del : ℝ) (he : 0 ≤ eta) (hd : 0 ≤ del)
    (hdig : ∀ c, ((univ.filter fun x => dig x = c).card : ℝ) ≤ eta * Fintype.card X)
    (hbad : ∀ o g, ((univ.filter (Bad o g)).card : ℝ) ≤ del * Fintype.card X)
    (Q : ℕ) (t : DT (S ⊕ Gp) X) (hQ : t.depthLE Q) :
    ((univ.filter fun G : S ⊕ Gp → X => Coll dig (t.log G fun _ => none) ∨
        Sol dig fld Bad (t.log G fun _ => none)).card : ℝ)
      ≤ Q * max del (Q * (max 1 (Fintype.card I) : ℕ) * eta) * Fintype.card (S ⊕ Gp → X) := by
  have := db_lemma (fun D => Coll dig D ∨ Sol dig fld Bad D)
    (max del (Q * (max 1 (Fintype.card I) : ℕ) * eta)) (le_max_of_le_left hd) Q (by simp [Coll, Sol])
    (fun D y h1 h2 h3 => by convert capacity dig fld Bad eta del he hd hdig hbad Q D y h1.le h2 h3) t hQ
  convert this
end CommitChallenge
end QueryDatabase
#print axioms QueryDatabase.db_lemma
#print axioms QueryDatabase.capacity
#print axioms QueryDatabase.commit_challenge_rom
