import Theorems.Fips186Second.Primes

/-! # The second text of FIPS 186-5: B.9 and RSA key pairs -/
namespace Standards.Fips186Second
open Fips186 (HashFunction Takes floorRoot InRange)
open Rfc8017 (Positive)

/-! ## Loops without a bound -/

section
variable {σ τ τ' β γ : Type}

private def step (o : IfEnds (Option β)) (next : IfEnds β) : IfEnds β := o.bind (·.elim next some)

private theorem search_step (trial : ℕ → IfEnds (Option β)) (i : ℕ) :
    search trial i = step (trial i) (search trial (i + 1)) := by
  rw [search]; split <;> simp [step, *]

private theorem search_succ (trial : ℕ → IfEnds (Option β)) : search trial 1 = search fun k => trial (k + 1) :=
  Option.ext fun _ => by simp only [search_from, zero_add, add_comm 1]

/-- A least fixed point `f` of `body` is a search, if one unfolding is one trial. `rep s` is the state of the loop before the
trials `trial s`, and `stop` a result that the loop returns one round before the search. -/
private theorem eq_search {body : (τ → IfEnds γ) → τ → IfEnds γ} {f : τ → IfEnds γ}
    (least : ∀ P : τ → γ → Prop, (∀ g, (∀ t r, g t = some r → P t r) → ∀ t r, body g t = some r → P t r) →
      ∀ t r, f t = some r → P t r)
    (fix : ∀ t, f t = body f t) (rep : σ → τ) (view : γ → β) (trial : σ → ℕ → IfEnds (Option β)) (next : σ → σ)
    (stop : σ → Option β) (I : σ → Prop)
    (keep : ∀ s, I s → trial s 0 = some none → I (next s) ∧ ∀ k, trial s (k + 1) = trial (next s) k)
    (stops : ∀ s r, stop s = some r → trial s 0 = some (some r))
    (unfolds : ∀ g s, I s → stop s = none → (body g (rep s)).map view =
      step (trial s 0) ((stop (next s)).elim ((g (rep (next s))).map view) some))
    (s : σ) (hs : I s) (go : stop s = none) : (f (rep s)).map view = search (trial s) := by
  have unfold (s) (hs : I s) (h : trial s 0 = some none) : search (trial s) = search (trial (next s)) := by
    rw [search_step, h, ← funext (keep s hs h).2, ← search_succ]; rfl
  refine Option.ext fun r => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, h', rfl⟩ := Option.map_eq_some_iff.1 h
    refine least (fun t r => ∀ s, I s → stop s = none → rep s = t → search (trial s) = some (view r)) ?_ _ r h' s hs go rfl
    rintro g ih _ r h s hs go rfl
    have e := unfolds g s hs go
    rw [h] at e
    rcases ht : trial s 0 with _ | _ | r' <;> rw [ht] at e
    · cases e
    · rw [unfold s hs ht]
      rcases hstop : stop (next s) with _ | r' <;> rw [hstop] at e
      · obtain ⟨r', e, e'⟩ := Option.map_eq_some_iff.1 e.symm
        exact e' ▸ ih _ _ e _ (keep s hs ht).1 hstop rfl
      · rw [search_step, stops _ _ hstop]; exact e.symm
    · rw [search_step, ht]; exact e.symm
  · obtain ⟨i, hi, below⟩ := search_eq_some.1 h
    clear h
    induction i generalizing s with
    | zero => rw [fix, unfolds f s hs go, hi]; rfl
    | succ i ih =>
      obtain ⟨hs', shift⟩ := keep s hs (below 0 (by omega))
      rw [fix, unfolds f s hs go, below 0 (by omega)]
      rcases hstop : stop (next s) with _ | r'
      · exact ih _ hs' hstop (shift i ▸ hi) fun j hj => shift j ▸ below _ (by omega)
      · have e := shift 0 ▸ stops _ _ hstop
        rcases i with _ | i
        · exact e.symm.trans hi |> Option.some.inj
        · cases e.symm.trans (below 1 (by omega))

/-- The same for a loop with two variables. -/
private theorem eq_search₂ {body : (τ → τ' → IfEnds γ) → τ → τ' → IfEnds γ} {f : τ → τ' → IfEnds γ}
    (least : ∀ P : τ → τ' → γ → Prop, (∀ g, (∀ t u r, g t u = some r → P t u r) → ∀ t u r, body g t u = some r → P t u r) →
      ∀ t u r, f t u = some r → P t u r)
    (fix : ∀ t u, f t u = body f t u) (rep : σ → τ) (rep' : σ → τ') (view : γ → β)
    (trial : σ → ℕ → IfEnds (Option β)) (next : σ → σ) (stop : σ → Option β) (I : σ → Prop)
    (keep : ∀ s, I s → trial s 0 = some none → I (next s) ∧ ∀ k, trial s (k + 1) = trial (next s) k)
    (stops : ∀ s r, stop s = some r → trial s 0 = some (some r))
    (unfolds : ∀ g s, I s → stop s = none → (body g (rep s) (rep' s)).map view =
      step (trial s 0) ((stop (next s)).elim ((g (rep (next s)) (rep' (next s))).map view) some))
    (s : σ) (hs : I s) (go : stop s = none) : (f (rep s) (rep' s)).map view = search (trial s) :=
  eq_search (body := fun g t => body g.curry t.1 t.2) (f := fun t => f t.1 t.2)
    (fun P h t => least (fun t u => P (t, u)) (fun g ih t u => h g.uncurry (fun t => ih t.1 t.2) (t, u)) t.1 t.2)
    (fun t => fix t.1 t.2) (fun s => (rep s, rep' s)) view trial next stop I keep stops (fun g => unfolds g.curry) s hs go

/-- The same without an invariant. -/
private theorem eq_search_state {body : (τ → τ' → IfEnds γ) → τ → τ' → IfEnds γ} {f : τ → τ' → IfEnds γ}
    (least : ∀ P : τ → τ' → γ → Prop, (∀ g, (∀ t u r, g t u = some r → P t u r) → ∀ t u r, body g t u = some r → P t u r) →
      ∀ t u r, f t u = some r → P t u r)
    (fix : ∀ t u, f t u = body f t u) (rep : ℕ → τ) (view : γ → β) (trial : ℕ → τ' → ℕ → IfEnds (Option β))
    (next : ℕ → ℕ) (next' : τ' → τ')
    (keep : ∀ s u, trial s u 0 = some none → ∀ k, trial s u (k + 1) = trial (next s) (next' u) k)
    (unfolds : ∀ g s u, (body g (rep s) u).map view = step (trial s u 0) ((g (rep (next s)) (next' u)).map view)) :
    ∀ s u, (f (rep s) u).map view = search (trial s u) := fun s u =>
  eq_search₂ least fix (fun s : ℕ × τ' => rep s.1) (·.2) view (fun s => trial s.1 s.2) (Prod.map next next')
    (fun _ => none) (fun _ => True) (fun s _ h => ⟨trivial, keep s.1 s.2 h⟩) nofun (fun g s _ _ => unfolds g s.1 s.2)
    (s, u) trivial rfl

/-- The same for a loop that only counts its rounds. -/
private theorem eq_search_count {body : (τ → IfEnds γ) → τ → IfEnds γ} {f : τ → IfEnds γ}
    (least : ∀ P : τ → γ → Prop, (∀ g, (∀ t r, g t = some r → P t r) → ∀ t r, body g t = some r → P t r) →
      ∀ t r, f t = some r → P t r)
    (fix : ∀ t, f t = body f t) (rep : ℕ → τ) (view : γ → β) (trial : ℕ → IfEnds (Option β))
    (unfolds : ∀ g j, (body g (rep j)).map view = step (trial j) ((g (rep (j + 1))).map view)) :
    (f (rep 0)).map view = search trial := by
  simpa using eq_search least fix rep view (fun j k => trial (j + k)) (· + 1) (fun _ => none) (fun _ => True)
    (fun j _ _ => ⟨trivial, fun k => by rw [add_assoc, add_comm 1]⟩) nofun (fun g j _ _ => unfolds g j) 0 trivial rfl

end

/-! ## The inputs of the second text as those of the first -/

def Mod8.listed : Mod8 ≃ {c : ℕ // c ∈ [1, 3, 5, 7]} where
  toFun c := ⟨c.val, by have := c.2; simp; omega⟩
  invFun c := ⟨c.val, by have := c.2; simp at this; omega⟩

theorem window_agrees (L x : ℕ) : Large L x ∧ x < 2 ^ L ↔ InRange L x := by
  rcases L with _ | L
  · simp [Large, InRange, floorRoot]; rintro rfl; simp
  · have := Nat.two_pow_pos (L + 1)
    rw [large_agrees (Nat.add_one_pos L), InRange]; omega

def Window.inRange {L : ℕ} : Window L ≃ {x // InRange L x} := .subtypeEquivRight (window_agrees L)

def Chance.starts {nlen : ℕ} (C : Chance (nlen / 2)) : Fips186.Starts nlen := fun j => ⟨Window.inRange (C.X j), C.test j⟩

def Start.search {N : ℕ} (S : Start N) : Fips186.Search N :=
  ⟨⟨⟨S.X.val, by have := S.X.2.1; omega⟩, S.X.2.1, len_agrees _ ▸ S.X.2.2⟩, S.test⟩

theorem apart_agrees (nlen x y : ℕ) : Apart (nlen / 2) x y ↔ ¬Fips186.close nlen x y := by
  simp only [Apart, Fips186.close, decide_eq_true_eq]; omega

/-! ## B.9 -/

private theorem residue_spec {r₁ r₂ : ℕ} (h : (2 * r₁).Coprime r₂) :
    residue r₁ r₂ ≡ 1 [MOD 2 * r₁] ∧ r₂ ∣ residue r₁ r₂ + 1 := by
  have pos : 0 < r₂ := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  obtain ⟨-, inv⟩ := reciprocal_spec (Nat.mod_lt r₁ pos)
    (by rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact h.coprime_mul_left)
  obtain ⟨k, hk⟩ := (((Nat.mod_modEq r₁ r₂).mul_right _).symm.trans inv).dvd
  refine ⟨by simp [residue, Nat.ModEq], Int.natCast_dvd_natCast.1 ⟨2 * k + 2 * r₁ * reciprocal (r₁ % r₂) r₂, ?_⟩⟩
  rw [residue]; zify [pos] at hk ⊢; linear_combination 2 * hk

theorem progression_none {r₁ r₂ : ℕ} (h : (2 * r₁).Coprime r₂) (y : ℕ) :
    y ≡ (progression r₁ r₂ none).2 [MOD (progression r₁ r₂ none).1] ↔ y ≡ 1 [MOD 2 * r₁] ∧ r₂ ∣ y + 1 := by
  obtain ⟨e₁, e₂⟩ := residue_spec h
  rw [progression, ← Nat.modEq_and_modEq_iff_modEq_mul h, ← Nat.modEq_zero_iff_dvd] at *
  exact and_congr ⟨(·.trans e₁), (·.trans e₁.symm)⟩
    ⟨fun e => (e.add_right 1).trans e₂, fun e => (e.trans e₂.symm).add_right_cancel' 1⟩

theorem progression_some {r₁ r₂ : ℕ} (h : (2 * r₁).Coprime r₂) (odd : Odd r₁) (c : Mod8) (y : ℕ) :
    y ≡ (progression r₁ r₂ (some c)).2 [MOD (progression r₁ r₂ (some c)).1] ↔
      y ≡ 1 [MOD 2 * r₁] ∧ r₂ ∣ y + 1 ∧ y ≡ c.val [MOD 8] := by
  have odd' : Odd (r₁ * r₂) := odd.mul (Nat.coprime_two_left.1 h.coprime_mul_right)
  have co : (r₁ * r₂).Coprime 8 := (Nat.coprime_two_right.2 odd').pow_right 3
  have hρ : residue r₁ r₂ % 2 = 1 := ((residue_spec h).1.of_mul_right r₁ :)
  have := c.2
  rw [← and_assoc, ← progression_none h]
  simp only [progression]
  generalize residue r₁ r₂ = ρ at *
  have e₁ : ρ + (r₁ * r₂) ^ 2 * (c.val + 7 * ρ) ≡ ρ [MOD r₁ * r₂] := by rw [sq, mul_assoc]; simp [Nat.ModEq]
  have e₂ : ρ + (r₁ * r₂) ^ 2 * (c.val + 7 * ρ) ≡ c.val [MOD 8] := by
    have : (r₁ * r₂) ^ 2 ≡ 1 [MOD 8] := by
      obtain ⟨k, hk⟩ := odd'
      obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
      rw [hk, show (2 * k + 1) ^ 2 = 1 + 8 * j by nlinarith]; simp [Nat.ModEq]
    exact ((this.mul_right _).add_left ρ).trans (by unfold Nat.ModEq; omega)
  rw [mul_assoc, mul_assoc, mul_comm 8, mul_comm 2, ← Nat.modEq_and_modEq_iff_modEq_mul co,
    ← Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_right.2 odd')]
  constructor
  · rintro ⟨a, b⟩
    have b := b.trans e₂
    exact ⟨⟨a.trans e₁, by unfold Nat.ModEq at *; omega⟩, b⟩
  · rintro ⟨⟨a, -⟩, b⟩
    exact ⟨a.trans e₁.symm, b.trans e₂.symm⟩

private theorem fits_iff {r₁ r₂ y : ℕ} (odd : Odd r₁) :
    Fips186.probablePrimeFactor.Fits r₁ r₂ y ↔ y ≡ 1 [MOD 2 * r₁] ∧ r₂ ∣ y + 1 := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul odd.coprime_two_left, and_assoc]
  exact (and_congr_left' Nat.odd_iff).trans <| and_congr_right fun h => and_congr_left' <|
    (Nat.modEq_iff_dvd' (by omega)).symm.trans Nat.ModEq.comm

section
variable {r₁ r₂ : Positive} (odd : Odd r₁.val) (co : (2 * r₁.val).Coprime r₂) (c : Option Mod8)
include odd co

private theorem first_candidate {R : ℤ} (hR : R ≡ 1 [ZMOD 2 * r₁] ∧ R ≡ -1 [ZMOD r₂]) (X : ℕ) :
    let Y := X + ((R - X) mod (2 * r₁ * r₂)).val
    (match c.map Mod8.listed with
      | none => some Y
      | some c => [Y, Y + 2 * r₁ * r₂, Y + 4 * r₁ * r₂, Y + 6 * r₁ * r₂].find? (· % 8 = c)) =
    some (member (progression r₁ r₂ c).1 (progression r₁ r₂ c).2
      (rank (progression r₁ r₂ c).1 (progression r₁ r₂ c).2 X)) := by
  intro Y
  have least : IsLeast {y | X ≤ y ∧ y ≡ (progression r₁ r₂ none).2 [MOD (progression r₁ r₂ none).1]} Y := by
    simpa only [progression_none co, fits_iff odd] using Fips186.probablePrimeFactor.step4 hR odd co X
  have pos := mul_pos r₁.2 r₂.2
  rcases c with _ | c
  · exact congrArg some (least.unique (member_rank (by simp only [progression]; nlinarith) _ X))
  obtain ⟨⟨le, e⟩, below⟩ := member_rank (m := (progression r₁ r₂ (some c)).1) (by simp only [progression]; nlinarith)
    (progression r₁ r₂ (some c)).2 X
  generalize member _ _ _ = Z at *
  simp only [progression_some co odd, ← and_assoc, ← progression_none co] at e below
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (least.2 ⟨le, e.1⟩)).1 (least.1.2.trans e.1.symm)
  have := least.2 ⟨le, e.1⟩
  obtain ⟨y, ⟨mem, hy⟩, unique⟩ := Fips186.probablePrimeFactor.step4_1 odd (Nat.coprime_two_left.1 co.coprime_mul_right)
    (((fits_iff odd).2 ((progression_none co Y).1 least.1.2)).1) (Mod8.listed c).2
  have hc : c.val % 8 = c.val := Nat.mod_eq_of_lt c.2.2
  have list (y : ℕ) : y ∈ [Y, Y + 2 * r₁ * r₂, Y + 4 * r₁ * r₂, Y + 6 * r₁ * r₂] ↔ ∃ j < 4, y = Y + 2 * r₁ * r₂ * j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, mul_assoc 2 r₁.val, mul_assoc 4, mul_assoc 6]
    refine ⟨?_, fun ⟨j, hj, e⟩ => by interval_cases j <;> omega⟩
    rintro (h | h | h | h)
    exacts [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩]
  obtain ⟨j, hj, rfl⟩ := (list y).1 mem
  have : Z ≤ _ := below ⟨⟨least.1.1.trans (Nat.le_add_right ..), .trans (by simp [Nat.ModEq, progression]) least.1.2⟩,
    hy.trans hc.symm⟩
  have hk : Z = Y + 2 * r₁ * r₂ * k := (Nat.sub_eq_iff_eq_add' ‹_›).1 hk
  have hZ := unique Z ⟨(list Z).2 ⟨k, by nlinarith, hk⟩, Eq.trans e.2 hc⟩
  change List.find? _ _ = _
  cases found : List.find? _ _
  · exact absurd (decide_eq_true hy) (List.find?_eq_none.1 found _ mem)
  · rw [hZ, unique _ ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩]

omit odd co in
private theorem scan_eq (test : ℕ → Test) (nlen e m r X t d i : ℕ) (hm : m = (progression r₁ r₂ c).1)
    (h : i + d = 20 * (nlen / 2)) :
    (if 20 * (nlen / 2) ≤ i then some (some none) else
      (Fips186.probablePrimeFactor.scan test r₁ r₂ nlen e (c.map Mod8.listed) (member m r (t + i)) i).map
        fun | .toStep3 => none | .failure => some none | .success Y => some (some (Y, X))) =
    search (fun i =>
      if i = 20 * (nlen / 2) then some (some (some none))
      else if 2 ^ (nlen / 2) ≤ member m r (t + i) then some (some none)
      else if (member m r (t + i) - 1).gcd e ≠ 1 then some none
      else (test i (member m r (t + i))).map fun prime =>
        if prime then some (some (some (member m r (t + i), X))) else none) i := by
  induction d generalizing i with
  | zero => rw [if_yes (by omega), search_step, if_yes (by omega)]; rfl
  | succ d ih =>
    have next : (if (c.map Mod8.listed).isSome then member m r (t + i) + 8 * r₁ * r₂
        else member m r (t + i) + 2 * r₁ * r₂) = member m r (t + (i + 1)) := by
      cases c <;> simp [hm, member, progression] <;> ring
    rw [if_no (by omega), Fips186.probablePrimeFactor.scan, search_step, if_no (show i ≠ _ by omega),
      ← ih (i + 1) (by omega)]
    simp only [next, ge_iff_le]
    split
    · rfl
    split
    · rw [if_no (not_not.2 ‹_›)]
      rcases test _ _ with _ | _ | _ <;> simp [step, apply_ite (Option.map _)]
    · simp [step, apply_ite (Option.map _), *]

omit co in
/-- For odd `r₁` and `r₂ > 1`. -/
theorem probablePrimeFactor_agrees (one : 1 < r₂.val) (nlen e : ℕ) (C : Chance (nlen / 2)) :
    probablePrimeFactor r₁ r₂ (nlen / 2) e c C.X C.test =
      Fips186.probablePrimeFactor r₁ r₂ nlen e (c.map Mod8.listed) C.starts := by
  obtain ⟨X, test⟩ := C
  rw [probablePrimeFactor, Fips186.probablePrimeFactor]
  by_cases co : (2 * r₁.val).gcd r₂ = 1
  swap
  · simp [co]
  obtain ⟨⟨u, hu⟩, v, hv⟩ := Fips186.probablePrimeFactor.inverses r₁.2 one co
  simp only [if_no (not_not.2 co), hu, hv]
  refine (eq_search_count (Fips186.probablePrimeFactor.search.partial_correctness r₁ r₂ nlen e _ _ _)
    (Fips186.probablePrimeFactor.search.eq_def r₁ r₂ nlen e _ _ _) id id _ fun g j => ?_).symm.trans Option.map_id'
  have pos : 0 < nlen / 2 := Nat.pos_of_ne_zero fun h => by have := (X 0).2; simp [h, Large] at this; simp [this.2] at this
  have key := scan_eq c (test j) nlen e _ (progression r₁ r₂ c).2 (X j).val (r₁ := r₁) (r₂ := r₂)
    (rank (progression r₁ r₂ c).1 (progression r₁ r₂ c).2 (X j).val) _ 0 rfl (zero_add _)
  have start := first_candidate odd co c (Fips186.probablePrimeFactor.crt hu hv) (X j).val
  dsimp only at start
  rw [← key, if_no (by omega)]
  have same : (Window.inRange (X j)).val = (X j).val := rfl
  cases c <;> simp only [Option.map_none, Option.map_some, Option.some.injEq, Option.map_id, id, Chance.starts,
    add_zero, same] at start ⊢ <;> simp only [start]
  all_goals rcases Fips186.probablePrimeFactor.scan .. with _ | _ | _ | _ <;> rfl

end

/-! ## 5.1, A.1 -/

theorem validLength_agrees (nlen : ℕ) : ValidLength nlen ↔ Fips186.validLength nlen := by simp [Fips186.validLength]
theorem validExponent_agrees (e : ℕ) : ValidExponent e ↔ Fips186.validExponent e := by simp [Fips186.validExponent]

theorem maximumProbable_agrees (L : ℕ) (c : Option Mod8) :
    maximumProbable L c = (Fips186.TableA1 (2 * L) (c.map Mod8.listed)).probable := by
  unfold maximumProbable Fips186.TableA1; cases c <;> grind

theorem criteria_agrees (nlen e p q d : ℕ) : Criteria (nlen / 2) e p q d ↔ Fips186.criteria nlen e p q d := by
  simp only [Criteria, Fips186.criteria, window_agrees, apart_agrees, validExponent_agrees, decide_eq_true_eq, and_assoc]

theorem keyPair_agrees (nlen n e d : ℕ) : KeyPair nlen n e d ↔ ∃ p q, Fips186.KeyPair nlen n e d p q := by
  simp only [KeyPair, Fips186.KeyPair, criteria_agrees, validLength_agrees, exists_and_left]

theorem conditions_agrees (L p p₁ p₂ : ℕ) (c : Option Mod8) :
    (Conditions L (maximumProvable L) p p₁ p₂ ↔ Fips186.Auxiliary p p₁ p₂ ∧
      (Fips186.TableA1 (2 * L)).Provable (Fips186.len p₁) (Fips186.len p₂)) ∧
    (Conditions L (maximumProbable L c) p p₁ p₂ ↔ Fips186.Auxiliary p p₁ p₂ ∧
      (Fips186.TableA1 (2 * L) (c.map Mod8.listed)).Probable (Fips186.len p₁) (Fips186.len p₂)) := by
  simp only [Conditions, Fips186.Auxiliary, Fips186.Lengths.Provable, Fips186.Lengths.Probable, ← minimum_agrees,
    ← maximumProvable_agrees, ← maximumProbable_agrees, len_agrees, and_assoc, gt_iff_lt, and_self]

/-- For an exponent below the least common multiple, as under the criteria. -/
theorem privateExponent_agrees {nlen e p q : ℕ} (h : e < (p - 1).lcm (q - 1)) :
    privateExponent (nlen / 2) e p q = Fips186.privateExponent nlen e p q := by
  rw [privateExponent, Fips186.privateExponent, Nat.mod_eq_of_lt h, inverse_agrees]
  cases Fips186.inverse .. <;> simp [Option.filter]; grind

theorem getSeed_agrees (nlen strength : ℕ) {n : ℕ} (draw : BitVec n) (h) :
    getSeed nlen strength (bitsMsb draw) h = (Fips186.getSeed nlen strength draw h).map bitsMsb := by
  simp only [getSeed, Fips186.getSeed, validLength_agrees]; split <;> simp [*]

variable {nlen : ℕ} (even : nlen % 2 = 0)

include even in
private theorem request_iff (e : ℕ) : Request (nlen / 2) e ↔ ¬nlen < 2048 ∧ Fips186.validExponent e := by
  rw [Request, validExponent_agrees, show 1024 ≤ nlen / 2 ↔ ¬nlen < 2048 by omega]

private theorem attempt_succ {α : Type} {make : ℕ → Option α} {position : α → ℕ} {start : ℕ} {a : α}
    (h : make start = some a) (k : ℕ) : attempt make position start (k + 1) = attempt make position (position a) k := by
  simp only [attempt, after_eq, Function.iterate_succ_apply, h]; rfl

section
variable (H : HashFunction) {seedlen : ℕ} [Takes H seedlen] (seed : BitVec seedlen)

private theorem provable_cases (L N₁ N₂ start e : ℕ) :
    (stream H seed).provablePrime L N₁ N₂ start e = none ∧
      Fips186.Provable_Prime_Construction H L N₁ N₂ (seed + .ofNat _ start) e = none ∨
    ∃ f, (stream H seed).provablePrime L N₁ N₂ start e = some f ∧
      Fips186.Provable_Prime_Construction H L N₁ N₂ (seed + .ofNat _ start) e =
        some (f.p, f.p₁, f.p₂, seed + .ofNat _ f.position) := by
  rw [← Stream.provablePrime_agrees]; cases Stream.provablePrime .. <;> simp [Strong.view]

private theorem provableQ_eq (e N₁ N₂ p start : ℕ) :
    (Fips186.provableQ H nlen e N₁ N₂ p (seed + .ofNat _ start)).map (·.map (p, ·)) = search fun k => some <|
      match attempt ((stream H seed).provablePrime (nlen / 2) N₁ N₂ · e) (·.position) start k with
      | none => some none
      | some q => if Apart (nlen / 2) p q.p then some (some (p, q.p)) else none := by
  refine eq_search (Fips186.provableQ.partial_correctness H nlen e N₁ N₂ p) (Fips186.provableQ.eq_def H nlen e N₁ N₂ p)
    (seed + .ofNat _ ·) _ (fun start k => some <|
      match attempt ((stream H seed).provablePrime (nlen / 2) N₁ N₂ · e) (·.position) start k with
      | none => some none
      | some q => if Apart (nlen / 2) p q.p then some (some (p, q.p)) else none)
    (fun s => ((stream H seed).provablePrime (nlen / 2) N₁ N₂ s e).elim 0 (·.position))
    (fun _ => none) (fun _ => True) (fun s _ h => ⟨trivial, fun k => ?_⟩) nofun (fun g s _ _ => ?_) start trivial rfl
  all_goals obtain ⟨e₁, e₂⟩ | ⟨f, e₁, e₂⟩ := provable_cases H seed (nlen / 2) N₁ N₂ s e
  · simp [attempt, after, e₁] at h
  · rw [attempt_succ (make := ((stream H seed).provablePrime _ N₁ N₂ · e)) e₁, e₁]; rfl
  · simp [attempt, after, e₁, e₂, step]
  · simp only [attempt, after, e₁, e₂, apart_agrees]; split <;> simp [step, *]

include even in
private theorem steps_agree (e strength : ℕ) (bitlen : Fin 4 → ℕ) :
    provableWithConditions (onSeeds H) (nlen / 2) e strength (bitsMsb seed) bitlen =
      Fips186.provableSteps H nlen e strength seed (bitlen 0) (bitlen 1) (bitlen 2) (bitlen 3) := by
  rw [provableWithConditions, Fips186.provableSteps]
  refine if_ctx_congr (by rw [request_iff even]; grind) (fun _ => rfl) fun _ => ?_
  obtain ⟨e₁, e₂⟩ | ⟨f, e₁, e₂⟩ := provable_cases H seed (nlen / 2) (bitlen 0) (bitlen 1) 0 e
  all_goals rw [BitVec.add_zero] at e₂; rw [e₁, e₂]
  exact (provableQ_eq ..).symm

theorem provable_agrees (e strength : ℕ) (suits) : provable (onSeeds H) (nlen / 2) e strength (bitsMsb seed) =
    Fips186.provablePrimes H nlen e strength seed suits :=
  (steps_agree suits.1 ..).trans (Fips186.provable_eq H suits).1.symm

theorem provableWithConditions_agrees (e strength : ℕ) (bitlen : Fin 4 → ℕ) (suits h) :
    provableWithConditions (onSeeds H) (nlen / 2) e strength (bitsMsb seed) bitlen =
      Fips186.provableWithProvable H nlen e strength seed (bitlen 0) (bitlen 1) (bitlen 2) (bitlen 3) suits h :=
  (steps_agree suits.1 ..).trans ((Fips186.provable_eq H suits).2 ..).symm

end

/-- The string after steps 4.2.1 and 5.2.1. -/
def Draw.string {L : ℕ} (draw : Draw L) : Vector Bool L :=
  draw.2.elim draw.1 fun top => bitsMsb (.ofNat L (top.val * 2 ^ (L - 2) + integer draw.1 % 2 ^ (L - 2)))

private theorem adjust_eq (a : Option Mod8) (x : ℕ) : Fips186.adjust (a.map Mod8.listed) x =
    a.elim (member 2 1 (rank 2 1 x)) fun a => member 8 a.val (rank 8 a.val x) := by
  refine (Fips186.adjust_isLeast _ x).unique ?_
  rcases a with _ | a
  · simpa [Nat.ModEq, Nat.odd_iff] using member_rank two_pos 1 x
  · have := a.2
    have e (y : ℕ) : y % 2 = 1 ∧ y % 8 = (Mod8.listed a).val ↔ y % 8 = a.val % 8 := by change _ ∧ _ = a.val ↔ _; omega
    simpa [Nat.ModEq, Nat.odd_iff, e] using member_rank (show 0 < 8 by omega) a.val x

theorem Draw.candidate_agrees {L : ℕ} (h : 2 ≤ L) (a : Option Mod8) (draw : Draw L) :
    draw.candidate a = Fips186.adjust (a.map Mod8.listed) (Fips186.bitStringToInteger draw.string) := by
  obtain ⟨x, _ | top⟩ := draw
  · rw [adjust_eq, ← integer_agrees]; cases a <;> rfl
  · have : 2 ^ L = 4 * 2 ^ (L - 2) := by rw [show 4 = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
    have := Nat.mod_lt (integer x) (Nat.two_pow_pos (L - 2))
    rw [adjust_eq, Draw.string, Option.elim_some, Fips186.bitStringToInteger, natOfBitsMsb_bitsMsb, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := Nat.mul_le_mul_right (2 ^ (L - 2)) top.is_le; dsimp only; omega)]
    cases a <;> rfl

private theorem count_succ (P : ℕ → Bool) (j : ℕ) : count P (j + 1) = count P j + (P j).toNat := by
  cases h : P j <;> simp [count, List.range_succ, h]

private theorem firstPrime_eq {body : (ℕ → ℕ → IfEnds (Option ℕ)) → ℕ → ℕ → IfEnds (Option ℕ)} {f}
    (least : ∀ P : ℕ → ℕ → Option ℕ → Prop, (∀ g, (∀ t u r, g t u = some r → P t u r) →
      ∀ t u r, body g t u = some r → P t u r) → ∀ t u r, f t u = some r → P t u r)
    (fix : ∀ t u, f t u = body f t u) {test : ℕ → Test} {e limit : ℕ} {c : ℕ → ℕ} {admitted : ℕ → Bool}
    (pos : 0 < limit)
    (h : ∀ g i j, body g i j = if ¬admitted (c j) then g i (j + 1) else
      (if (c j - 1).gcd e = 1 then test j (c j) else pure false) >>= fun b =>
        if b then pure (some (c j)) else if i + 1 ≥ limit then pure none else g (i + 1) (j + 1)) :
    firstPrime e limit c admitted test = f 0 0 := by
  have := eq_search₂ least fix (count (admitted ∘ c)) id id (fun j k =>
      if count (admitted ∘ c) (j + k) = limit then some (some none)
      else if admitted (c (j + k)) ∧ (c (j + k) - 1).gcd e = 1 then
        (test (j + k) (c (j + k))).map fun prime => if prime then some (some (c (j + k))) else none
      else some none) (· + 1) (fun j => if count (admitted ∘ c) j = limit then some none else none)
    (count (admitted ∘ c) · ≤ limit) (fun j le h => ⟨?_, fun k => by rw [add_assoc, add_comm 1]⟩)
    (fun j r h => ?_) (fun g j le go => ?_) 0 (Nat.zero_le _) (if_no pos.ne _ _)
  · simp only [zero_add, id, Option.map_id_fun] at this; exact this.symm
  · have : count (admitted ∘ c) j ≠ limit := fun e => by simp [e] at h
    have := Bool.toNat_le ((admitted ∘ c) j)
    rw [count_succ]; omega
  · split at h <;> cases h
    exact if_yes ‹_› _ _
  · have ne : count (admitted ∘ c) j ≠ limit := fun e => by simp [e] at go
    simp only [h, add_zero, if_no ne, count_succ, Function.comp, id, Option.map_id]
    cases admitted (c j)
    · simp [step, ne]
    · have : limit ≤ count (admitted ∘ c) j + 1 ↔ count (admitted ∘ c) j + 1 = limit := by omega
      split
      · contradiction
      by_cases hg : (c j - 1).gcd e = 1
      · rcases test _ _ with _ | _ | _ <;> simp [step, *]
        split <;> rfl
      · simp [step, *]; split <;> rfl

theorem probable_agrees (e : ℕ) (a b : Option Mod8) (drawP drawQ : ℕ → Draw (nlen / 2)) (testP testQ : ℕ → Test) :
    probable (nlen / 2) e a b drawP drawQ testP testQ =
      Fips186.probablePrimes nlen e (a.map Mod8.listed) (b.map Mod8.listed) (fun j => ⟨(drawP j).string, testP j⟩)
        (fun j => ⟨(drawQ j).string, testQ j⟩) even := by
  simp only [probable, Fips186.probablePrimes, request_iff even]
  by_cases h : nlen < 2048
  · simp [h]
  by_cases he : Fips186.validExponent e
  swap
  · simp [h, he]
  have large := large_agrees (show 0 < nlen / 2 by omega)
  have candidate := Draw.candidate_agrees (show 2 ≤ nlen / 2 by omega)
  rw [firstPrime_eq (Fips186.probableP.partial_correctness nlen e (a.map Mod8.listed)
    fun j => ⟨(drawP j).string, testP j⟩) (Fips186.probableP.eq_def _ _ _ _) (by omega) fun g i j => by
      simp [candidate, large, show 10 * (nlen / 2) = 5 * nlen by omega]]
  have (p : ℕ) := firstPrime_eq (Fips186.probableQ.partial_correctness nlen e (b.map Mod8.listed) p
    fun j => ⟨(drawQ j).string, testQ j⟩) (Fips186.probableQ.eq_def _ _ _ _ _) (limit := 20 * (nlen / 2))
    (test := testQ) (e := e)
    (c := fun j => (drawQ j).candidate b) (admitted := fun q => Large (nlen / 2) q ∧ Apart (nlen / 2) p q) (by omega)
    fun g i j => by
      simp [candidate, large, apart_agrees, show 20 * (nlen / 2) = 10 * nlen by omega]; grind
  simp only [this, h, he]
  rfl

include even in
theorem lengths_agrees (a b : Option Mod8) (bitlen : Fin 4 → ℕ) : Lengths (nlen / 2) a b bitlen ↔
    (Fips186.TableA1 nlen (a.map Mod8.listed)).Probable (bitlen 0) (bitlen 1) ∧
    (Fips186.TableA1 nlen (b.map Mod8.listed)).Probable (bitlen 2) (bitlen 3) := by
  conv_rhs => rw [show nlen = 2 * (nlen / 2) by omega]
  simp only [Lengths, Fips186.Lengths.Probable, ← minimum_agrees, ← maximumProbable_agrees, Fin.forall_fin_succ]
  simp [show Fin.succ (2 : Fin 3) = 3 from rfl]; tauto

section
variable (H : HashFunction) {seedlen : ℕ} [Takes H seedlen] (seed : BitVec seedlen)

private theorem two_cases (N₁ N₂ start : ℕ) :
    (stream H seed).twoPrimes N₁ N₂ start = none ∧ (Fips186.ST_Random_Prime H N₁ (seed + .ofNat _ start) = none ∨
      ∃ r₁ s₁ c₁, Fips186.ST_Random_Prime H N₁ (seed + .ofNat _ start) = some (r₁, s₁, c₁) ∧
        Fips186.ST_Random_Prime H N₂ s₁ = none) ∨
    ∃ r₁ s₁ c₁ r₂ s c₂, Fips186.ST_Random_Prime H N₁ (seed + .ofNat _ start) = some (r₁, s₁, c₁) ∧
      Fips186.ST_Random_Prime H N₂ s₁ = some (r₂, seed + .ofNat _ s, c₂) ∧
      (stream H seed).twoPrimes N₁ N₂ start = some ((r₁.val, r₂.val), s) ∧ Odd r₁.val ∧ 1 < r₂.val := by
  obtain ⟨e₁, e₁'⟩ | ⟨r₁, s₁, _, e₁, e₁'⟩ := randomPrime_cases H seed N₁ start
  · simp [Stream.twoPrimes, e₁, e₁']
  obtain ⟨e₂, e₂'⟩ | ⟨r₂, s₂, _, e₂, e₂'⟩ := randomPrime_cases H seed N₂ s₁
  · exact .inl ⟨by simp [Stream.twoPrimes, e₁, e₂], .inr ⟨_, _, _, e₁', e₂'⟩⟩
  exact .inr ⟨_, _, _, _, _, _, e₁', e₂', by simp [Stream.twoPrimes, e₁, e₂],
    Nat.odd_iff.2 (Fips186.ST_Random_Prime_success H e₁').2.1, (Fips186.ST_Random_Prime_success H e₂').1.one_lt⟩

theorem probableWithProvable_agrees (e strength : ℕ) (a b : Option Mod8) (bitlen : Fin 4 → ℕ)
    (Cp : Chance (nlen / 2)) (Cq : ℕ → Chance (nlen / 2)) (suits h) :
    probableWithProvable (onSeeds H) (nlen / 2) e strength (bitsMsb seed) a b bitlen Cp Cq h =
      Fips186.probableWithProvable H nlen e strength seed (a.map Mod8.listed) (b.map Mod8.listed) (bitlen 0)
        (bitlen 1) (bitlen 2) (bitlen 3) Cp.starts (Cq · |>.starts) suits ((lengths_agrees suits.1 ..).1 h) := by
  have even := suits.1
  have q (p X : ℕ) := eq_search_state
    (Fips186.probableWithProvable.q.partial_correctness H nlen e (b.map Mod8.listed) (bitlen 2) (bitlen 3) p X
      (Cq · |>.starts)) (Fips186.probableWithProvable.q.eq_def H _ _ _ _ _ _ _ _)
    (seed + .ofNat _ ·) (·.map (p, ·))
    (fun s j k => (Option.bind (some ((attempt ((stream H seed).twoPrimes (bitlen 2) (bitlen 3)) (·.2) s k).map (·.1))) fun
        | none => some none
        | some (r₁, r₂) => probablePrimeFactor r₁ r₂ (nlen / 2) e b (Cq (j + k)).X (Cq (j + k)).test).map fun
      | none => some none
      | some (q, Xq) => if Apart (nlen / 2) p q ∧ Apart (nlen / 2) X Xq then some (some (p, q)) else none)
    (fun s => ((stream H seed).twoPrimes (bitlen 2) (bitlen 3) s).elim 0 (·.2)) (· + 1)
    (fun s j h k => by
      cases e : (stream H seed).twoPrimes (bitlen 2) (bitlen 3) s
      · simp [attempt, after, e] at h
      · rw [attempt_succ e, add_assoc, add_comm 1]; rfl)
    fun g s j => by
      obtain ⟨e₀, e₁ | ⟨_, _, _, e₁, e₂⟩⟩ | ⟨r₁, _, _, r₂, s, _, e₁, e₂, e₀, odd, one⟩ :=
        two_cases H seed (bitlen 2) (bitlen 3) s
      · simp [attempt, after, step, *]
      · simp [attempt, after, step, *]
      simp only [attempt, after, e₀, e₁, e₂, Option.map_some, Option.bind_some, add_zero, probablePrimeFactor_agrees odd b one,
        apart_agrees, Option.elim_some]
      rcases Fips186.probablePrimeFactor .. with _ | _ | ⟨q, Y⟩ <;> simp [step]
      split <;> grind
  simp only [probableWithProvable, Fips186.probableWithProvable, request_iff even]
  by_cases h : nlen < 2048
  · simp [h]
  by_cases he : Fips186.validExponent e
  swap
  · simp [h, he]
  by_cases hs : seedlen < 2 * strength
  · simp [h, he, hs]
  rw [if_no (by simp [h, he]; omega), if_no h, if_no (not_not.2 he), if_no hs]
  obtain ⟨e₀, e₁ | ⟨_, _, _, e₁, e₂⟩⟩ | ⟨r₁, _, _, r₂, s, _, e₁, e₂, e₀, odd, one⟩ :=
    two_cases H seed (bitlen 0) (bitlen 1) 0
  all_goals rw [BitVec.add_zero] at e₁; simp only [fromAuxiliary, e₀, e₁]
  · rfl
  · rw [e₂]; rfl
  simp only [e₂, Option.map_some, Option.bind_some, probablePrimeFactor_agrees odd a one]
  rcases Fips186.probablePrimeFactor .. with _ | _ | ⟨p, X⟩
  · rfl
  · rfl
  have := q p X s 0
  simp only [zero_add] at this
  refine this.symm.trans ?_
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases Fips186.probableWithProvable.q .. with _ | _ | _ <;> rfl

end

theorem Start.prime_agrees {N : ℕ} (S : Start N) : S.prime = S.search.prime.map (·.val) := by
  simpa [Start.prime, Fips186.Search.prime, Start.search] using (eq_search₂ (Fips186.firstPrime.partial_correctness S.test)
    (Fips186.firstPrime.eq_def S.test) (fun i => ⟨S.X.val + 2 * i, by have := S.X.2.1; omega⟩) id (·.val)
    (fun j k => (S.test (j + k) (S.X.val + 2 * (j + k))).map fun prime =>
      if prime then some (S.X.val + 2 * (j + k)) else none) (· + 1) (fun _ => none) (fun _ => True)
    (fun j _ _ => ⟨trivial, fun k => by rw [add_assoc, add_comm 1]⟩) nofun
    (fun g i _ _ => by dsimp only [id, add_zero]; rcases S.test _ _ with _ | _ | _ <;> rfl) 0 trivial rfl).symm

private theorem both_cases {N₁ N₂ : ℕ} (h : 1 < N₂) (S₁ : Start N₁) (S₂ : Start N₂) :
    let both : IfEnds (Option (ℕ × ℕ)) := S₁.prime.bind fun r₁ => S₂.prime.map fun r₂ => some (r₁, r₂)
    both = none ∧ (S₁.search.prime = none ∨ S₂.search.prime = none) ∨
    ∃ r₁ r₂, S₁.search.prime = some r₁ ∧ S₂.search.prime = some r₂ ∧
      both = some (some (r₁.val, r₂.val)) ∧ Odd r₁.val ∧ 1 < r₂.val := by
  simp only [Start.prime_agrees]
  rcases e₁ : S₁.search.prime with _ | r₁
  · simp
  rcases e₂ : S₂.search.prime with _ | r₂
  · simp
  refine .inr ⟨r₁, r₂, rfl, rfl, rfl, (Fips186.firstPrime_length e₁).1, ?_⟩
  have := (Fips186.firstPrime_length e₂).2
  by_contra lt
  rw [show r₂.val = 1 by have := r₂.2; omega, show Fips186.len 1 = 1 from rfl] at this; omega

theorem probableWithProbable_agrees (e : ℕ) (a b : Option Mod8) (bitlen : Fin 4 → ℕ) (Sp Sq)
    (Cp : Chance (nlen / 2)) (Cq : ℕ → Chance (nlen / 2)) (h) :
    probableWithProbable (nlen / 2) e a b bitlen Sp Sq Cp Cq h =
      Fips186.probableWithProbable nlen e (a.map Mod8.listed) (b.map Mod8.listed) Sp.1.search Sp.2.search Cp.starts
        (Sq · |>.1.search) (Sq · |>.2.search) (Cq · |>.starts) even ((lengths_agrees even ..).1 h) := by
  have long (i) : 1 < bitlen i := by have := h.1 i; unfold minimum at this; grind
  simp only [probableWithProbable, Fips186.probableWithProbable, request_iff even, fromAuxiliary]
  by_cases h : nlen < 2048
  · simp [h]
  by_cases he : Fips186.validExponent e
  swap
  · simp [h, he]
  rw [if_no (by simp [h, he]), if_no h, if_no (not_not.2 he)]
  obtain ⟨e₀, e₁ | e₁⟩ | ⟨r₁, r₂, e₁, e₂, e₀, odd, one⟩ := both_cases (long 1) Sp.1 Sp.2
  · simp [e₀, e₁]
  · simp [e₀, e₁]
  simp only [e₀, e₁, e₂, Option.bind_some, Option.bind_eq_bind, probablePrimeFactor_agrees odd a one]
  rcases Fips186.probablePrimeFactor .. with _ | _ | ⟨p, X⟩
  · rfl
  · rfl
  refine (eq_search_count (Fips186.probableWithProbable.q.partial_correctness nlen e (b.map Mod8.listed)
    p X (Sq · |>.1.search) (Sq · |>.2.search) (Cq · |>.starts))
    (Fips186.probableWithProbable.q.eq_def _ _ _ _ _ _ _ _) id (·.map (p, ·)) _ fun g j => ?_).symm.trans ?_
  · obtain ⟨e₀, e₁ | e₁⟩ | ⟨r₁, r₂, e₁, e₂, e₀, odd, one⟩ := both_cases (long 3) (Sq j).1 (Sq j).2
    · simp [e₀, e₁, step]
    · simp [e₀, e₁, step]
    simp only [e₀, e₁, e₂, id, Option.bind_some, Option.bind_eq_bind,
      probablePrimeFactor_agrees odd b one, apart_agrees]
    rcases Fips186.probablePrimeFactor .. with _ | _ | ⟨q, Y⟩ <;> simp [step]
    split <;> grind
  · simp only [Option.bind_some, id]
    rcases Fips186.probableWithProbable.q .. with _ | _ | _ <;> rfl

end Standards.Fips186Second
