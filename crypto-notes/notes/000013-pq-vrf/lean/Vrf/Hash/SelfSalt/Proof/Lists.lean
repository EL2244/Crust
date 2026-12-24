import Vrf.Hash.SelfSalt.Statement
/-! Histories under a fixed step. -/
namespace Vrf.Hash.SelfSalt
open Classical
variable {V : Type} {f : ℕ → V → V → V}

theorem fill_succ (f : ℕ → V → V → V) (i k y z) :
    fill (M := Id) f i (k + 1) y z = List.append (fill (M := Id) f i k (f (i + k + 1) y z) y) [z] := rfl
theorem fill_spec (f : ℕ → V → V → V) (i k y z) : ∃ u v h, fill (M := Id) f i k y z = u :: v :: h ∧ h.length = k ∧
    ∀ l, History f i u v (h ++ l) ↔ History f (i + k) y z l := by
  induction k generalizing y z with
  | zero => exact ⟨y, z, [], rfl, rfl, fun _ => Iff.rfl⟩
  | succ k ih =>
    obtain ⟨u, v, h, e, n, s⟩ := ih (f (i + k + 1) y z) y
    refine ⟨u, v, h ++ [z], by rw [fill_succ, e]; rfl, by simp [n], fun l => ?_⟩
    rw [List.append_assoc, s]; simp [History, Nat.add_assoc]
theorem fill_drop (f : ℕ → V → V → V) (i k y z) :
    List.drop 2 (fill (M := Id) f i (k + 2) y z) = fill (M := Id) f (i + 2) k y z := by
  induction k generalizing y z with
  | zero => rfl
  | succ k ih =>
    obtain ⟨u, v, h, e, -⟩ := fill_spec f i (k + 2) (f (i + (k + 2) + 1) y z) y
    rw [show k + 1 + 2 = k + 2 + 1 from rfl, fill_succ, fill_succ f (i + 2), show i + 2 + k + 1 = i + (k + 2) + 1 by omega, ← ih, e]; rfl
/-- The values that a run claims, with those of skipped slots computed and nothing checked. -/
def replay {M : Type → Type _} [Monad M] (F : ℕ → V → V → M V) : (i : ℕ) → List (Move V) → M (List V)
  | _, [] => pure []
  | i, .next z :: l => (z :: ·) <$> replay F (i + 1) l
  | i, .jump k y z :: l => do let c ← fill F (i + 2) k y z; (c ++ ·) <$> replay F (i + k + 2) l
theorem skips_cons (m : Move V) (l) : skips [m :: l] = m.skips + skips [l] := by simp [skips]
section
variable [DecidableEq V]
theorem follow_next (i u v z l) : follow (M := Id) f i u v (.next z :: l) =
    if f (i + 1) v z = u then Option.map (z :: ·) (follow (M := Id) f (i + 1) v z l) else none := rfl
theorem follow_jump (i u v k y z l) : follow (M := Id) f i u v (.jump k y z :: l) =
    if List.take 2 (fill (M := Id) f i (k + 2) y z) = [u, v] then
      Option.map (List.drop 2 (fill (M := Id) f i (k + 2) y z) ++ ·) (follow (M := Id) f (i + k + 2) y z l) else none := rfl
theorem follow_some {i u v run h} (a : follow (M := Id) f i u v run = some h) :
    History f i u v h ∧ h.length = run.length + skips [run] ∧ replay (M := Id) f i run = h := by
  induction run generalizing i u v h with
  | nil => cases a; exact ⟨trivial, rfl, rfl⟩
  | cons m l ih =>
    cases m with
    | next z =>
      rw [follow_next] at a; split at a
      · obtain ⟨h', e, rfl⟩ := Option.map_eq_some_iff.1 a
        obtain ⟨p, n, r⟩ := ih e
        exact ⟨⟨‹_›, p⟩, by simp [n, skips_cons, Move.skips]; omega, congrArg (z :: ·) r⟩
      · cases a
    | jump k y z =>
      rw [follow_jump] at a; split at a
      · rename_i c
        obtain ⟨h', e, rfl⟩ := Option.map_eq_some_iff.1 a
        obtain ⟨p, n, r⟩ := ih e
        have d := fill_drop f i k y z
        obtain ⟨u', v', g, e', n', s⟩ := fill_spec f i (k + 2) y z
        rw [e'] at c d ⊢
        obtain ⟨rfl, rfl⟩ : u' = u ∧ v' = v := by simpa using c
        refine ⟨(s _).2 p, by simp [n, n', skips_cons, Move.skips]; omega, ?_⟩
        show List.append (fill (M := Id) f (i + 2) k y z) (replay (M := Id) f _ l) = _
        rw [← d, r]; rfl
      · cases a
theorem follow_plain (i u v h) : follow (M := Id) f i u v (h.map .next) = if History f i u v h then some h else none := by
  induction h generalizing i u v with
  | nil => simp [History]; rfl
  | cons z l ih =>
    rw [List.map_cons, follow_next, ih]
    by_cases a : f (i + 1) v z = u <;> by_cases b : History f (i + 1) v z l <;> simp [History, a, b]
end
theorem histories : Histories := fun _ _ _ _ _ _ =>
  ⟨follow_plain _ _ _, fun _ _ a => ⟨(follow_some a).1, (follow_some a).2.1⟩⟩

/-- x(s − 1) on the history h. -/
abbrev at' (u v : V) (h : List V) (s : ℕ) : V := (u :: v :: h).getD s u
theorem history_iff {i u v h} (d : V) : History f i u v h ↔ ∀ t < h.length,
    f (i + t + 1) ((u :: v :: h).getD (t + 1) d) ((u :: v :: h).getD (t + 2) d) = (u :: v :: h).getD t d := by
  induction h generalizing i u v with
  | nil => simp [History]
  | cons z l ih =>
    rw [History, ih]
    refine ⟨fun a t ht => ?_, fun a => ⟨a 0 (by simp), fun t ht => ?_⟩⟩
    · cases t with
      | zero => exact a.1
      | succ t => have := a.2 t (by simpa using ht); rwa [show i + 1 + t + 1 = i + (t + 1) + 1 by omega] at this
    · have := a (t + 1) (by simpa using ht); rwa [show i + 1 + t + 1 = i + (t + 1) + 1 by omega]
theorem History.link {u v h t} (a : History f 0 u v h) (ht : t < h.length) :
    f (t + 1) (at' u v h (t + 1)) (at' u v h (t + 2)) = at' u v h t := by
  simpa only [Nat.zero_add] using (history_iff u).1 a t ht
theorem mem_values {C : Set (List V)} {t b} (u v : V) : b ∈ values C t ↔ ∃ h ∈ C, t < h.length ∧ at' u v h (t + 2) = b := by
  refine exists_congr fun h => and_congr_right fun _ => ?_
  by_cases c : t < h.length <;> simp [at', c]
variable (u v : V) (C : Set (List V))
/-- Two histories first differ at a slot after which one goes on. -/
def Split : Prop := ∃ c : List V × List V × ℕ, c.1 ∈ C ∧ c.2.1 ∈ C ∧ c.2.2 + 1 < c.1.length ∧ c.2.2 < c.2.1.length ∧
  at' u v c.2.1 c.2.2 = at' u v c.1 c.2.2 ∧ at' u v c.2.1 (c.2.2 + 1) = at' u v c.1 (c.2.2 + 1) ∧
  at' u v c.1 (c.2.2 + 2) ≠ at' u v c.2.1 (c.2.2 + 2)
/-- 32 values of one slot follow the same two values. -/
def Crowd : Prop := ∃ c : ℕ × V × V × Finset V, c.2.2.2.card = 32 ∧ ∀ b ∈ c.2.2.2, ∃ h ∈ C, c.1 < h.length ∧
  at' u v h c.1 = c.2.1 ∧ at' u v h (c.1 + 1) = c.2.2.1 ∧ at' u v h (c.1 + 2) = b
variable {u v C}
theorem agree (n : ¬ Split u v C) {g h} (hg : g ∈ C) (hh : h ∈ C) (s : ℕ) (a : s < g.length + 1) (b : s < h.length + 2) :
    at' u v h s = at' u v g s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases s with _ | _ | t
    · rfl
    · rfl
    · by_contra c
      exact n ⟨(g, h, t), hg, hh, by simp; omega, by simp; omega, ih t (by omega) (by omega) (by omega),
        ih (t + 1) (by omega) (by omega) (by omega), fun e => c e.symm⟩
theorem single (n : ¬ Split u v C) (t) (a : (values C (t + 1)).Nonempty) : (values C t).Subsingleton := by
  obtain ⟨_, a⟩ := a
  obtain ⟨g, hg, l, -⟩ := (mem_values u v).1 a
  intro x hx y hy
  obtain ⟨h, hh, l₁, rfl⟩ := (mem_values u v).1 hx
  obtain ⟨h', hh', l₂, rfl⟩ := (mem_values u v).1 hy
  rw [agree n hg hh _ (by omega) (by omega), agree n hg hh' _ (by omega) (by omega)]
theorem shared (n : ¬ Split u v C) (t) : ∃ y a, ∀ b ∈ values C t, ∃ h ∈ C, t < h.length ∧
    at' u v h t = y ∧ at' u v h (t + 1) = a ∧ at' u v h (t + 2) = b := by
  rcases (values C t).eq_empty_or_nonempty with e | ⟨_, a⟩
  · exact ⟨u, u, by simp [e]⟩
  obtain ⟨g, hg, l, -⟩ := (mem_values u v).1 a
  refine ⟨at' u v g t, at' u v g (t + 1), fun b hb => ?_⟩
  obtain ⟨h, hh, l', e⟩ := (mem_values u v).1 hb
  exact ⟨h, hh, l', agree n hg hh _ (by omega) (by omega), agree n hg hh _ (by omega) (by omega), e⟩
theorem unsound (u v : V) (n : ¬ Sound C) : Split u v C ∨ Crowd u v C := by
  by_contra c
  obtain ⟨c, c'⟩ := not_or.1 c
  refine n fun t => ⟨single c t, ?_⟩
  by_contra l
  obtain ⟨S, hS, e⟩ := Set.exists_subset_encard_eq (s := values C t) (k := 32) (Order.add_one_le_of_lt (not_le.1 l))
  have fin := Set.finite_of_encard_eq_coe (k := 32) e
  obtain ⟨y, a, k⟩ := shared c t
  refine c' ⟨(t, y, a, fin.toFinset), ?_, fun b hb => k b (hS (by simpa using hb))⟩
  have := fin.encard_eq_coe_toFinset_card; rw [e] at this; exact_mod_cast this.symm
theorem forks_hold : Forks := by
  intro V f u v C hC x k
  have n : ¬ Split u v C := fun ⟨⟨g, h, t⟩, hg, hh, l, l', e, e', d⟩ => d (k g hg h hh t l l'
    (by have a := (hC g hg).link (t := t) (by simp at l; omega); have b := (hC h hh).link l'
        rw [e, e'] at b; exact a.trans b.symm) ((hC g hg).link l))
  refine fun t => ⟨single n t, ?_⟩
  obtain ⟨y, a, k⟩ := shared n t
  refine ⟨a, y, fun b hb => ?_⟩
  obtain ⟨h, hh, l, rfl, rfl, rfl⟩ := k b hb
  exact (hC h hh).link l
theorem mean_holds : Mean := by
  intro V C n s
  induction n with
  | zero => simp
  | succ n ih =>
    clear ih
    have down : ∀ t, (values C (t + 1)).Nonempty → (values C t).Nonempty := fun t ⟨x, h, hh, e⟩ =>
      ⟨h[t]'(by have := (List.getElem?_eq_some_iff.1 e).1; omega), h, hh, List.getElem?_eq_getElem _⟩
    have all : ∀ m, ∑ t ∈ Finset.range (m + 1), (values C t).encard ≤ (m + 1 : ℕ) + 30 ∧
        ((values C (m + 1)).Nonempty → ∑ t ∈ Finset.range (m + 1), (values C t).encard ≤ (m + 1 : ℕ)) := by
      intro m
      induction m with
      | zero => exact ⟨by simpa using (s 0).2.trans_eq (by norm_num), fun a => by simpa using Set.encard_le_one_iff_subsingleton.2 ((s 0).1 a)⟩
      | succ m ih =>
        rw [Finset.sum_range_succ]
        refine ⟨?_, fun a => ?_⟩
        · rcases (values C (m + 1)).eq_empty_or_nonempty with e | a
          · rw [e, Set.encard_empty, add_zero]; exact ih.1.trans (by gcongr; omega)
          · exact (add_le_add (ih.2 a) (s _).2).trans (by push_cast; rw [add_assoc (_ + 1 : ℕ∞)]; rfl)
        · exact (add_le_add (ih.2 (down _ a)) (Set.encard_le_one_iff_subsingleton.2 ((s _).1 a))).trans (by push_cast; rfl)
    exact (all n).1
end Vrf.Hash.SelfSalt
