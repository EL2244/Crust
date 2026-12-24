import Standards.Sp80038a.Lemmas
import Standards.Sp80038aSecond

/-! The two texts of SP 800-38A define the same functions. Each theorem has the name that the second text gives to
the definitions that it equates, with the first text on the left. -/
namespace Standards.Sp80038aSecond
open Sp80038a (term assign sequence)
variable {α β : Type} {b s m n : Nat}

/-- Two loops from `a` to `c` keep a relation `R i`, which holds before the passes for `i`. -/
theorem foldl_between₂ {a c : Nat} (R : Nat → α → β → Prop) (f : α → {i // a ≤ i ∧ i ≤ c} → α)
    (g : β → {i // a ≤ i ∧ i ≤ c} → β) {x : α} {y : β} (hac : a ≤ c + 1) (start : R a x y)
    (step : ∀ i h x y, R i x y → R (i + 1) (f x ⟨i, h⟩) (g y ⟨i, h⟩)) :
    R (c + 1) ((between a c).foldl f x) ((between a c).foldl g y) := by
  have := foldl_between (fun i (p : α × β) => R i p.1 p.2) (fun p i => (f p.1 i, g p.2 i)) (s := (x, y)) hac start
    fun i h p => step i h p.1 p.2
  rwa [← List.foldl_hom Prod.fst (g₂ := f) fun _ _ => rfl, ← List.foldl_hom Prod.snd (g₂ := g) fun _ _ => rfl] at this

theorem foldl_between_one (f : α → {i // 1 ≤ i ∧ i ≤ n} → α) (x : α) (h : 1 ≤ n) :
    (between 1 n).foldl f x = (between 2 n).foldl (fun x i => f x ⟨i.val, by omega⟩) (f x ⟨1, by omega⟩) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [between, List.finRange_succ, List.foldl_map, ← Nat.add_assoc, Nat.add_right_comm 1 _ 1]
  rfl

/-- Outside the part, a block is unchanged. -/
theorem Part.getElem_increment_outside (part : Part b m) (T : Block b) (p : Nat) (hp : p < b)
    (h : ∀ i : Fin m, part.position[i].val ≠ p) : (part.increment T)[p] = T[p] := by
  simp only [Part.increment, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  have (X : Vector Bool m) (l : List (Fin m)) (T : Block b) :
      (l.foldl (fun T j => T.set part.position[j] X[j]) T)[p] = T[p] := by
    induction l generalizing T with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons, ih]; exact Vector.getElem_set_ne _ _ (h i)
  exact this ..

/-- The bits of the part are incremented. -/
theorem Part.getElem_increment_inside (part : Part b m) (T : Block b) (i : Fin m) :
    (part.increment T)[part.position[i]] = (Sp80038aSecond.increment (part.position.map fun p => T[p]))[i] := by
  simp only [Part.increment, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  have (X : Vector Bool m) (l : List (Fin m)) (T : Block b) (h : i ∈ l ∨ T[part.position[i]] = X[i]) :
      (l.foldl (fun T j => T.set part.position[j] X[j]) T)[part.position[i]] = X[i] := by
    induction l generalizing T with
    | nil => simpa using h
    | cons j l ih =>
      refine ih _ ?_
      by_cases e : i = j
      · subst e; exact .inr (Vector.getElem_set_self _)
      · have := part.increasing i j; have := part.increasing j i
        have ne : part.position[j].val ≠ part.position[i].val := by omega
        exact h.imp (by simp [e]) (Vector.getElem_set_ne _ _ ne).trans
  exact this _ _ _ (.inl (List.mem_finRange i))

namespace Agree

theorem Block : Sp80038a.Block = Sp80038aSecond.Block := rfl

theorem CBC_Encrypt : @Sp80038a.CBC_Encryption = @Sp80038aSecond.CBC_Encrypt := by
  funext b n f IV P h
  simp only [Sp80038a.CBC_Encryption, Sp80038aSecond.CBC_Encrypt, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [foldl_between_one _ _ h]
  congr 1
  funext C ⟨j, hj⟩
  simp only [if_no (show j ≠ 1 by omega)]; rfl

theorem CBC_Decrypt : @Sp80038a.CBC_Decryption = @Sp80038aSecond.CBC_Decrypt := by
  funext b n f IV C h
  simp only [Sp80038a.CBC_Decryption, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  refine Vector.ext fun i hi => foldl_between (fun k (P : Vector _ n) => ∀ i (hi : i < n), i + 1 < k →
    P[i] = (Sp80038aSecond.CBC_Decrypt f IV C h)[i]) _ (by omega) ?_ ?_ i hi (by omega)
  · intro i hi h
    obtain rfl : i = 0 := by omega
    simp [assign, term, Sp80038aSecond.CBC_Decrypt]
  · intro k hk P ih i hi h
    by_cases e : k = i + 1
    · subst e; simp [assign, term, Sp80038aSecond.CBC_Decrypt, show i ≠ 0 by omega]
    · exact (Vector.getElem_set_ne _ _ (by simp only []; omega)).trans (ih i hi (by omega))

theorem CFB_Encrypt : @Sp80038a.CFB_Encryption = fun b n s => @Sp80038aSecond.CFB_Encrypt b s n := by
  funext b n s f IV X h
  simp only [Sp80038a.CFB_Encryption, Sp80038aSecond.CFB_Encrypt, ite_pure_yield, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure]
  refine (foldl_between₂ (fun k (x : Vector _ n × Vector _ n × Vector _ n) (y : Sp80038a.Block b × Vector _ n) =>
    x.2.2 = y.2 ∧ (k = 1 → y.1 = IV) ∧ ∀ h : 2 ≤ k ∧ k ≤ n + 1, x.1[k - 2] = y.1) _ _ (by omega)
    ⟨rfl, fun _ => rfl, by omega⟩ ?_).1
  rintro k hk ⟨I, O, Y⟩ ⟨I', _⟩ ⟨rfl, one, more⟩
  by_cases e : k = 1
  · subst e; cases one rfl; simp [assign, term]
  · cases more (by omega); simp [assign, term, e, show 2 ≤ k by omega, show k ≠ 0 by omega, Nat.sub_sub]

theorem CFB_Decrypt : @Sp80038a.CFB_Decryption = fun b n s => @Sp80038aSecond.CFB_Decrypt b s n := by
  funext b n s f IV X h
  simp only [Sp80038a.CFB_Decryption, Sp80038aSecond.CFB_Decrypt, ite_pure_yield, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure]
  refine (foldl_between₂ (fun k (x : Vector _ n × Vector _ n × Vector _ n) (y : Sp80038a.Block b × Vector _ n) =>
    x.2.2 = y.2 ∧ (k = 1 → y.1 = IV) ∧ ∀ h : 2 ≤ k ∧ k ≤ n + 1, x.1[k - 2] = y.1) _ _ (by omega)
    ⟨rfl, fun _ => rfl, by omega⟩ ?_).1
  rintro k hk ⟨I, O, Y⟩ ⟨I', _⟩ ⟨rfl, one, more⟩
  by_cases e : k = 1
  · subst e; cases one rfl; simp [assign, term]
  · cases more (by omega); simp [assign, term, e, show 2 ≤ k by omega, show k ≠ 0 by omega, Nat.sub_sub]

theorem increment : @Sp80038a.increment = @Sp80038aSecond.increment := rfl

theorem incrementLSB (X : Sp80038a.Block b) (h) : Sp80038a.incrementLSB m X h = (Part.least m h).increment X := by
  ext p hp
  by_cases low : p < b - m
  · rw [Part.getElem_increment_outside _ _ _ _ fun i => by simp [Part.least]; omega]
    simp [Sp80038a.incrementLSB, low]
  · have := (Part.least m h).getElem_increment_inside X ⟨p - (b - m), by omega⟩
    have e : (Part.least m h).position.map (fun p => X[p]) = LSB m X := by ext; simp [Part.least]
    simp [Part.least, show b - m + (p - (b - m)) = p by omega] at this
    simp [Sp80038a.incrementLSB, Vector.getElem_append, low, increment, ← e, this, Part.least]

/-- The two texts have the same parts, as masks and as positions. -/
theorem parts : (∀ part : Sp80038a.Part b, ∃ part' : Part b part.size, ∀ p, p ∈ part'.position ↔ part.mask[p]) ∧
    ∀ part' : Part b m, ∃ part : Sp80038a.Part b, ∀ p, p ∈ part'.position ↔ part.mask[p] := by
  refine ⟨fun part => ⟨⟨⟨part.positions.toArray, by simp⟩, fun i j lt => ?_, part.size_bounds.1⟩, fun p => ?_⟩,
    fun part' => ⟨⟨.ofFn fun p => p ∈ part'.position, ?_⟩, by simp⟩⟩
  · simpa using List.pairwise_iff_getElem.1 part.positions_increasing i j i.2 j.2 lt
  · simp [part.mem_positions]
  · have := part'.positive
    exact Vector.mem_iff_getElem.2 ⟨part'.position[0], by omega, by simp⟩

theorem incrementPart (part : Sp80038a.Part b) (part' : Part b m) (same : ∀ p, p ∈ part'.position ↔ part.mask[p]) :
    part.increment = part'.increment := by
  funext X
  refine (part.eq_increment part'.position (List.pairwise_iff_getElem.2 fun i j hi hj lt => ?_) same X _
    (fun i hi => part'.getElem_increment_inside X ⟨i, hi⟩) fun p hp e => part'.getElem_increment_outside X p hp ?_).symm
  · simpa using part'.increasing ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ lt
  · intro i _
    have := (same part'.position[i]).1 (by simp)
    simp_all

theorem counters : @Sp80038a.counters = @Sp80038aSecond.counters := by
  funext b inc T₁ n h
  simp only [Sp80038a.counters, Sp80038aSecond.counters, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  refine Vector.ext fun i hi => foldl_between₂ (fun k (T T' : Vector _ n) => ∀ i (hi : i < n), i + 1 < k →
    T[i] = T'[i]) _ _ (by omega) ?_ ?_ i hi (by omega)
  · intro i hi h
    obtain rfl : i = 0 := by omega
    simp [assign]
  · intro k hk T T' ih i hi h
    simp only [assign, term, Vector.getElem_set]
    split
    · exact congrArg inc (ih _ _ (by omega))
    · exact ih i hi (by omega)

theorem nextInitial (T : Vector (Sp80038a.Block b) n) (h) :
    Sp80038a.nextInitial m T h = Sp80038aSecond.nextInitial (Part.least m h.2) T h.1 := incrementLSB ..

theorem nextInitialPart (part : Sp80038a.Part b) (part' : Part b m) (same : ∀ p, p ∈ part'.position ↔ part.mask[p])
    (T : Vector (Sp80038a.Block b) n) (h) : part.nextInitial T h = Sp80038aSecond.nextInitial part' T h :=
  congrFun (incrementPart part part' same) _

theorem nonceCounters : @Sp80038a.nonceCounters = @Sp80038aSecond.nonceCounters := rfl

end Agree
end Standards.Sp80038aSecond
