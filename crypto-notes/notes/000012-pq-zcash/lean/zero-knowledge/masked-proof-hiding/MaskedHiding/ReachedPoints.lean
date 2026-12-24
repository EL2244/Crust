import MaskedHiding.QueryClosure
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {X Y Sn Λ An τ : Type}

def rch (F : τ → List An → τ × Option An) (ok : List An → Prop) (p : List An → X) (i : ℕ) :
    ℕ → τ → List An → Option X
  | 0, _, _ => none
  | k + 1, t, as => if as.length = i then some (p as) else (F t as).2.elim none fun a =>
      if ok (a :: as) then rch F ok p i k (F t as).1 (a :: as) else none

theorem rch_some {F : τ → List An → τ × Option An} {ok} {p : List An → X} {i x} :
    ∀ k t as, rch F ok p i k t as = some x →
      as.length ≤ i ∧ i < as.length + k ∧ ∃ l : List An, l.length = i ∧ x = p l
  | 0, _, _, h => by cases h
  | k + 1, t, as, h => by
    simp only [rch] at h
    split_ifs at h with c
    · exact ⟨by omega, by omega, as, c, (Option.some.inj h).symm⟩
    · rcases e : (F t as).2 with _ | a <;> simp only [e, Option.elim] at h
      · cases h
      · split_ifs at h
        have := rch_some k _ _ h
        simp only [List.length_cons] at this
        exact ⟨by omega, by omega, this.2.2⟩

theorem rch_succ {F : τ → List An → τ × Option An} {ok} {p : List An → X} {i x} :
    ∀ k t as, as.length ≤ i → rch F ok p (i + 1) k t as = some x → ∃ t' l a, rch F ok p i k t as = some (p l) ∧
      l.length = i ∧ (F t' l).2 = some a ∧ x = p (a :: l)
  | 0, _, _, _, h => by cases h
  | k + 1, t, as, hi, h => by
    simp only [rch] at h ⊢
    rw [if_neg (by omega)] at h
    rcases e : (F t as).2 with _ | a <;> simp only [e, Option.elim] at h ⊢
    · cases h
    · split_ifs at h with c
      by_cases c' : as.length = i
      · refine ⟨t, as, a, by simp [c'], c', e, ?_⟩
        rcases k with _ | k
        · cases h
        · simpa [rch, c'] using h.symm
      · simp only [if_neg c', if_pos c]
        exact rch_succ k _ _ (by simp; omega) h

theorem rch_acc (F : τ → List An → τ × Option An) (ok) (p : List An → X) (i x) (φ : List An → ℝ)
    (φ0 : ∀ as, 0 ≤ φ as) (φ1 : ∀ as, as.length = i → p as = x → φ as = 1) :
    ∀ k t as, rch F ok p i k t as = some x → 1 ≤ acc F ok φ k t as
  | 0, _, _, h => by cases h
  | k + 1, t, as, h => by
    simp only [rch, acc] at h ⊢
    split_ifs at h with c
    · rw [φ1 as c (Option.some.inj h)]
      rcases (F t as).2 with _ | a
      · simp
      · simp only [Option.elim_some]; split_ifs
        · linarith [acc_nonneg F ok φ0 k (F t as).1 (a :: as)]
        · simp
    · rcases e : (F t as).2 with _ | a <;> simp only [e, Option.elim] at h ⊢
      · cases h
      · split_ifs at h with c2
        rw [if_pos c2]
        linarith [φ0 as, rch_acc F ok p i x φ φ0 φ1 k _ _ h]

theorem loop_congr {F F' : τ → List An → τ × Option An} (ok) (Inv : τ → List An → Prop)
    (h : ∀ t as, Inv t as → F' t as = F t as ∧ ∀ a, Inv (F t as).1 (a :: as)) :
    ∀ k t as, Inv t as → loop F' ok k t as = loop F ok k t as
  | 0, _, _, _ => rfl
  | k + 1, t, as, hi => by
    simp only [loop, (h t as hi).1, fun a => loop_congr ok Inv h k _ _ ((h t as hi).2 a)]

theorem zloop_inv {F : τ → List An → τ × Option An} (ok) (Inv : τ → Prop)
    (h : ∀ t as, Inv t → Inv (F t as).1) : ∀ k t as, Inv t → Inv (loop F ok k t as).1
  | 0, _, _, hi => hi
  | k + 1, t, as, hi => by
    simp only [loop]
    rcases (F t as).2 with _ | a
    · exact h t as hi
    · simp only [Option.elim_some]; split_ifs
      · exact zloop_inv ok Inv h k _ _ (h t as hi)
      · exact h t as hi

variable (Wf : Λ → List An → X → Y → Λ × Option An) (ok : List An → Prop) (p : List An → X)
def FO (O : X → Y) (L : Λ) (as : List An) := Wf L as (p as) (O (p as))

theorem loc (O O' : X → Y) (m : ℕ) : ∀ k L as,
    (∀ i < m, ∀ x, rch (FO Wf p O) ok p i k L as = some x → O' x = O x) →
    (∀ i ≤ m, rch (FO Wf p O') ok p i k L as = rch (FO Wf p O) ok p i k L as) ∧
    (as.length + k ≤ m → loop (FO Wf p O') ok k L as = loop (FO Wf p O) ok k L as)
  | 0, _, _, _ => ⟨fun _ _ => rfl, fun _ => rfl⟩
  | k + 1, L, as, h => by
    by_cases hm : as.length < m
    · have e : FO Wf p O' L as = FO Wf p O L as := by
        simp only [FO, h _ hm (p as) (by simp [rch])]
      simp only [rch, loop, e]
      rcases e2 : (FO Wf p O L as).2 with _ | a
      · exact ⟨fun _ _ => rfl, fun _ => rfl⟩
      · by_cases c : ok (a :: as)
        · have := loc O O' m k (FO Wf p O L as).1 (a :: as) fun i hi x hx => h i hi x (by
            have := (rch_some _ _ _ hx).1
            simp only [List.length_cons] at this
            simp only [rch, e2, Option.elim_some, if_pos c, hx]; rw [if_neg (by omega)])
          simp only [Option.elim_some, if_pos c]
          exact ⟨fun i hi => by rw [this.1 i hi], fun hk => this.2 (by simp; omega)⟩
        · simp [c]
    · refine ⟨fun i hi => ?_, fun hk => by omega⟩
      by_cases c : as.length = i
      · simp [rch, c]
      · have z : ∀ O, rch (FO Wf p O) ok p i (k + 1) L as = none := fun O => by
          rcases e : rch (FO Wf p O) ok p i (k + 1) L as with _ | x
          · rfl
          · have := (rch_some _ _ _ e).1; omega
        rw [z, z]

variable {cls : X → Sn} {num : ℕ → Sn} {n : ℕ} (hnum : ∀ i < n, ∀ j < n, num i = num j → i = j)
  (hp : ∀ as, cls (p as) = num as.length)
include hp in
theorem rch_cls {F : τ → List An → τ × Option An} {i x k t as} (h : rch F ok p i k t as = some x) :
    cls x = num i := by
  obtain ⟨-, -, l, rfl, rfl⟩ := rch_some _ _ _ h; exact hp l

theorem G1_none {fr : ℕ → Prop} (h : ∀ j, ¬ fr j) (ρ : Sn → Y) (O L) :
    loop (fun t as => G1 cls fr Wf ρ t as (p as)) ok n (O, L) []
      = ((O, (loop (FO Wf p O) ok n L []).1), (loop (FO Wf p O) ok n L []).2) :=
  loop_map (F := FO Wf p O) (fun L => (O, L)) ok n (fun t as _ => by simp only [G1, if_neg (h _)]; rfl)
    n L [] (by simp)

include hnum hp in
theorem peel {fr fr' : ℕ → Prop} {i : ℕ} (h1 : fr i) (h2 : ∀ j < i, ¬ fr j) (h3 : ∀ j, fr' j ↔ fr j ∧ j ≠ i)
    (ρ : Sn → Y) (O : X → Y) : ∀ k L as, as.length ≤ i → as.length + k = n →
    loop (fun t as => G1 cls fr Wf ρ t as (p as)) ok k (O, L) as
      = loop (fun t as => G1 cls fr' Wf ρ t as (p as)) ok k
        ((rch (FO Wf p O) ok p i k L as).elim O fun z => Function.update O z (ρ (num i)), L) as
  | 0, _, _, _, _ => rfl
  | k + 1, L, as, hi, hk => by
    have n' : ¬ fr' as.length := fun h => h2 _ (lt_of_le_of_ne hi ((h3 _).mp h).2) ((h3 _).mp h).1
    by_cases c : as.length = i
    · have e : G1 cls fr Wf ρ (O, L) as (p as)
          = G1 cls fr' Wf ρ (Function.update O (p as) (ρ (num i)), L) as (p as) := by
        simp only [G1, if_neg n', hp]; simp only [c, if_pos h1]
      have g := fun t a => loop_congr (F' := fun t as => G1 cls fr Wf ρ t as (p as))
        (F := fun t as => G1 cls fr' Wf ρ t as (p as)) ok (fun _ as => i < as.length)
        (fun t as h => ⟨by
          have : fr' as.length = fr as.length := by rw [h3]; simp; omega
          simp only [G1, this], fun a => by simp; omega⟩) k t (a :: as) (by simp; omega)
      simp only [loop, rch, if_pos c, Option.elim_some, e, g]
    · have e0 : G1 cls fr Wf ρ (O, L) as (p as) = ((O, (FO Wf p O L as).1), (FO Wf p O L as).2) := by
        simp only [G1, if_neg (h2 _ (lt_of_le_of_ne hi c))]; rfl
      have e1 : ∀ O', O' (p as) = O (p as) →
          G1 cls fr' Wf ρ (O', L) as (p as) = ((O', (FO Wf p O L as).1), (FO Wf p O L as).2) := fun O' h => by
        simp only [G1, if_neg n', G0, h]; rfl
      have e2 : ((rch (FO Wf p O) ok p i (k + 1) L as).elim O fun z => Function.update O z (ρ (num i))) (p as)
          = O (p as) := by
        rcases e : rch (FO Wf p O) ok p i (k + 1) L as with _ | z
        · rfl
        · refine Function.update_of_ne (a := p as) (a' := z) (fun h => c ?_) _ O
          have := (rch_some _ _ _ e).2.1
          exact hnum _ (by omega) _ (by omega) (by rw [← hp, h, rch_cls ok p hp e])
      simp only [loop, e0, e1 _ e2]
      simp only [rch, if_neg c]
      rcases (FO Wf p O L as).2 with _ | a
      · rfl
      · simp only [Option.elim_some]; split_ifs
        · exact peel h1 h2 h3 ρ O k _ _ (by simp; omega) (by simp; omega)
        · rfl

/-- the point reached at step i -/
def xi (n : ℕ) (L : Λ) (i : ℕ) (O : X → Y) : Option X := rch (FO Wf p O) ok p i n L []

theorem xi_n (L : Λ) (O : X → Y) : xi Wf ok p n L n O = none := by
  rcases e : xi Wf ok p n L n O with _ | x
  · rfl
  · have := (rch_some _ _ _ e).2.1; simp at this

include hnum hp in
theorem xi_up (L : Λ) {i j : ℕ} (h : i ≤ j) (O y) :
    xi Wf ok p n L i (up (xi Wf ok p n L j) O y) = xi Wf ok p n L i O := by
  refine (loc Wf ok p O _ j n L [] fun i' hi x hx => ?_).1 i h
  unfold up
  rcases e : xi Wf ok p n L j O with _ | z
  · rfl
  · refine Function.update_of_ne (a := x) (a' := z) (fun k => ?_) _ O
    have := (rch_some _ _ _ e).2.1
    simp at this
    have := hnum i' (by omega) j this (by rw [← rch_cls ok p hp hx, k, rch_cls ok p hp e])
    omega

include hnum hp in
theorem two_loop {R : Type} (post : Λ × List An × Option An → R) (L : Λ) {i j : ℕ} (h : i < j ∨ i = n)
    (hj : j < n) :
    Two cls (fun O => post (loop (FO Wf p O) ok n L [])) (xi Wf ok p n L i) (xi Wf ok p n L j) where
  h0 := xi_up Wf ok p hnum hp L le_rfl
  h1 := xi_up Wf ok p hnum hp L le_rfl
  h01 O y := by
    rcases h with h | rfl
    · exact xi_up Wf ok p hnum hp L h.le O y
    · rw [xi_n, xi_n]
  ne O a b ea eb k := by
    have := (rch_some _ _ _ ea).2.1
    simp at this
    have := hnum i this j hj (by rw [← rch_cls ok p hp ea, k, rch_cls ok p hp eb])
    omega
  one c g := by
    refine ⟨if h : ∃ m < n, num m = c then (xi Wf ok p n L h.choose g).toFinset else ∅, ?_, fun O O' k => ?_⟩
    · split_ifs with h
      · cases xi Wf ok p n L h.choose g <;> simp
      · simp
    have := loc Wf ok p (pc cls c g O') (pc cls c g O) n n L [] fun m hm x hx => by
      unfold pc; split_ifs with e
      · have em : num m = c := by rw [← e, rch_cls ok p hp hx]
        have h : ∃ m < n, num m = c := ⟨m, hm, em⟩
        have hc : h.choose = m := hnum _ h.choose_spec.1 _ hm (h.choose_spec.2.trans em.symm)
        refine k x ?_
        rw [dif_pos h, hc, Option.mem_toFinset, Option.mem_def, ← hx]
        refine (loc Wf ok p (pc cls c g O') g m n L [] fun m' hm' z hz => ?_).1 m le_rfl
        unfold pc; rw [if_neg]
        intro e'
        have := hnum m' (by omega) m hm (by rw [← rch_cls ok p hp hz, e', em])
        omega
      · rfl
    simp only [xi, this.2 (by simp), this.1 i (by omega), this.1 j (by omega)]
end MaskedHiding
