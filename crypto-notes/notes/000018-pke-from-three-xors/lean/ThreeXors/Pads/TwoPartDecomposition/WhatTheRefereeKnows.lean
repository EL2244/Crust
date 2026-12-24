import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps

/-! # What the referee knows after each round

The notation for the proof of Lemma 17.18. The blocks form teams, and each team has its own digest. After n rounds the
referee knows the functions of the blocks and of the first n digests (`Det`). Their combinations with products of at
most e coefficients of these digests form graded classes (`Fil`), and one short list of such products serves a whole
class (`Fil.expand`). -/

noncomputable section
namespace Pke.Halving.GameStep
open Finset Pke.Keys Pke.BiasedNoise.Node Pke.LocalGenerators Classical

variable {K f T m R Rb N : ℕ}

/-- The indices of the blocks, or players: `N` teams of `T` blocks, and the extra block `none`. -/
abbrev Pl (N T : ℕ) : Type := Option (Fin N × Fin T)

/-- The coordinates of a point: the bits of `K` pointers and the bits of all the blocks. Functions of pointers and
blocks thus become tables. -/
abbrev Pt (K f N T : ℕ) : Type := (Fin K × Fin f) ⊕ (Pl N T × Fin f)

/-- The pointers in a point. -/
def gP (x : Pt K f N T → F2) : Fin K → V f := fun a j => x (.inl (a, j))

/-- The blocks in a point. -/
def gY (x : Pt K f N T → F2) : Pl N T → V f := fun i j => x (.inr (i, j))

/-- The coordinates of the block `i`, which is the window of the player `i`. -/
def gH (K f : ℕ) (i : Pl N T) : Finset (Pt K f N T) := univ.image fun j : Fin f => .inr (i, j)

/-- The point with given pointers and blocks. -/
def enc (p : Fin K → V f) (y : Pl N T → V f) : Pt K f N T → F2 := Sum.elim (fun c => p c.1 c.2) fun c => y c.1 c.2

/-- The blocks of the team `q`. -/
def team (q : Fin N) (y : Pl N T → V f) : Fin T → V f := fun t => y (some (q, t))

/-- A change inside one block preserves the pointers and the other blocks. -/
theorem off {i : Pl N T} {x x' : Pt K f N T → F2} (e : ∀ c ∉ gH K f i, x c = x' c) :
    gP x = gP x' ∧ ∀ j, j ≠ i → gY x j = gY x' j :=
  ⟨funext fun a => funext fun j => e _ (by simp [gH]), fun j hj => funext fun b => e _ (by
    simp only [gH, mem_image, mem_univ, true_and, not_exists]
    intro c hc
    exact hj (congrArg Prod.fst (Sum.inr.inj hc)).symm)⟩

/-- A change inside a block of one team preserves the earlier teams. -/
theorem earlier_team_unchanged {q q' : Fin N} {t : Fin T} {x x' : Pt K f N T → F2}
    (e : ∀ c ∉ gH K f (some (q, t)), x c = x' c) (h : q'.1 < q.1) :
    team q' (gY x) = team q' (gY x') := funext fun t' => (off e).2 _ fun c => by
  have := congrArg (fun i : Fin N × Fin T => i.1.1) (Option.some.inj c)
  simp at this; omega

variable (ζ : (Fin K → V f) → (Fin T → V f) → V m) (c : Fin R → (Fin K → V f) → (Fin T → V f) → F2)

/-- The digest of the pointers that is made with the team `q`. -/
def vw (q : Fin N) (x : Pt K f N T → F2) : V m := ζ (gP x) (team q (gY x))

/-- The referee knows `σ` after `n` rounds: it is determined by the blocks and the first `n` digests. This is the
paper's ring 𝒜 with the index `n - 1`. -/
def Det {α : Type} (n : ℕ) (σ : (Pt K f N T → F2) → α) : Prop :=
  ∀ x x', gY x = gY x' → (∀ q : Fin N, q.1 < n → vw ζ q x = vw ζ q x') → σ x = σ x'

/-- A product of coefficients of digests, each given by a team and an index into the list `c`. -/
def mon (l : List (Fin N × Fin R)) (x : Pt K f N T → F2) : F2 := (l.map fun o => c o.2 (gP x) (team o.1 (gY x))).prod

/-- `σ` is a combination of functions that the referee knows after `n` rounds, each multiplied by at most `e`
coefficients of the first `n` digests. -/
def Fil (n e : ℕ) (σ : Table (Pt K f N T)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (t : ι → List (Fin N × Fin R)) (W : ι → Table (Pt K f N T)),
    (∀ i, (t i).length ≤ e ∧ (∀ o ∈ t i, o.1.1 < n) ∧ Det ζ n (W i)) ∧ ∀ x, σ x = ∑ i, mon c (t i) x * W i x

variable {ζ c}

theorem Det.mono {α : Type} {n n' : ℕ} {σ : (Pt K f N T → F2) → α} (h : Det ζ n σ) (le : n ≤ n') : Det ζ n' σ :=
  fun x x' e e' => h x x' e fun q hq => e' q (hq.trans_le le)

theorem mon_append (l l' : List (Fin N × Fin R)) (x) : mon c (l ++ l') x = mon c l x * mon c l' x := by
  simp only [mon, List.map_append, List.prod_append]

theorem mon_cons (o) (l : List (Fin N × Fin R)) (x) :
    mon c (o :: l) x = c o.2 (gP x) (team o.1 (gY x)) * mon c l x := by
  simp only [mon, List.map_cons, List.prod_cons]

/-- Coefficients from the earlier teams are blind to each block of the team `q`. -/
theorem mon_blind_to_later_team {q : Fin N} {t : Fin T} {x x' : Pt K f N T → F2}
    (e : ∀ c ∉ gH K f (some (q, t)), x c = x' c) :
    ∀ l : List (Fin N × Fin R), (∀ o ∈ l, o.1.1 < q.1) → mon c l x = mon c l x'
  | [], _ => rfl
  | o :: l, h => by
    rw [mon_cons, mon_cons, mon_blind_to_later_team e l fun o' ho => h o' (List.mem_cons_of_mem _ ho), (off e).1,
      earlier_team_unchanged e (h o List.mem_cons_self)]

/-- All coefficients are blind to the extra block. -/
theorem mon_spare {x x' : Pt K f N T → F2} (e : ∀ c ∉ gH K f (none : Pl N T), x c = x' c) :
    ∀ l : List (Fin N × Fin R), mon c l x = mon c l x'
  | [] => rfl
  | o :: l => by
    have : team o.1 (gY x) = team o.1 (gY x') := funext fun t => (off e).2 _ nofun
    rw [mon_cons, mon_cons, mon_spare e l, (off e).1, this]

/-- A function that is determined by the value of `k` is a function of that value. -/
theorem factor {α β : Type} (k : α → β) (σ : α → F2) (h : ∀ x x', k x = k x' → σ x = σ x') :
    ∃ g : β → F2, ∀ x, σ x = g (k x) :=
  ⟨fun b => if e : ∃ x, k x = b then σ e.choose else 0, fun x => by
    have e : ∃ x', k x' = k x := ⟨x, rfl⟩
    simp only [dite_eq_left e]
    exact h _ _ e.choose_spec.symm⟩

namespace Fil
variable {n n' e e' : ℕ} {σ σ' : Table (Pt K f N T)}

theorem mono (h : Fil ζ c n e σ) (hn : n ≤ n') (he : e ≤ e') : Fil ζ c n' e' σ :=
  let ⟨ι, i, t, W, ok, eq⟩ := h
  ⟨ι, i, t, W, fun j => ⟨(ok j).1.trans he, fun o ho => ((ok j).2.1 o ho).trans_le hn, (ok j).2.2.mono hn⟩, eq⟩

theorem congr (h : Fil ζ c n e σ) (q : ∀ x, σ' x = σ x) : Fil ζ c n e σ' := (funext q : σ' = σ) ▸ h

theorem const (a : F2) : Fil ζ c n e fun _ : Pt K f N T → F2 => a :=
  ⟨Unit, inferInstance, fun _ => [], fun _ _ => a, fun _ => ⟨Nat.zero_le _, nofun, fun _ _ _ _ => rfl⟩,
    fun x => by simp [mon]⟩

theorem add (h : Fil ζ c n e σ) (h' : Fil ζ c n e σ') : Fil ζ c n e fun x => σ x + σ' x := by
  obtain ⟨ι, _, t, W, ok, eq⟩ := h
  obtain ⟨ι', _, t', W', ok', eq'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim t t', Sum.elim W W', ?_, fun x => ?_⟩
  · rintro (i | i)
    exacts [ok i, ok' i]
  · beta_reduce
    rw [Fintype.sum_sum_type, eq, eq']; rfl

theorem mul (h : Fil ζ c n e σ) (h' : Fil ζ c n e' σ') : Fil ζ c n (e + e') fun x => σ x * σ' x := by
  obtain ⟨ι, _, t, W, ok, eq⟩ := h
  obtain ⟨ι', _, t', W', ok', eq'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun p => t p.1 ++ t' p.2, fun p x => W p.1 x * W' p.2 x,
    fun p => ⟨?_, fun o ho => ?_, fun x x' a b => ?_⟩, fun x => ?_⟩
  · rw [List.length_append]; exact Nat.add_le_add (ok _).1 (ok' _).1
  · exact (List.mem_append.1 ho).elim ((ok _).2.1 o) ((ok' _).2.1 o)
  · show W p.1 x * W' p.2 x = W p.1 x' * W' p.2 x'
    rw [(ok _).2.2 x x' a b, (ok' _).2.2 x x' a b]
  · beta_reduce
    rw [eq, eq', Fintype.sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    (try beta_reduce); (try dsimp only); rw [mon_append]; ring

theorem sum {κ : Type} (s : Finset κ) {g : κ → Table (Pt K f N T)} (h : ∀ k ∈ s, Fil ζ c n e (g k)) :
    Fil ζ c n e fun x => ∑ k ∈ s, g k x := by
  induction s using Finset.cons_induction with
  | empty => exact (const 0).congr fun x => sum_empty
  | cons a s ha ih =>
    exact ((h a (mem_cons_self ..)).add (ih fun k hk => h k (mem_cons_of_mem hk))).congr fun x => sum_cons ha

/-- What the referee knows needs no coefficients. -/
theorem ofDet (h : Det ζ n σ) : Fil ζ c n 0 σ :=
  ⟨Unit, inferInstance, fun _ => [], fun _ => σ, fun _ => ⟨le_rfl, nofun, h⟩, fun x => by simp [mon]⟩

/-- A product of at most `e` coefficients of the first `n` digests lies in the class. -/
theorem ofMon {l : List (Fin N × Fin R)} (h : l.length ≤ e ∧ ∀ o ∈ l, o.1.1 < n) : Fil ζ c n e (mon c l) :=
  ⟨Unit, inferInstance, fun _ => l, fun _ _ => 1, fun _ => ⟨h.1, h.2, fun _ _ _ _ => rfl⟩, fun x => by simp⟩

/-- The classes are graded by the number of coefficients, so they can be used in the halving argument. -/
theorem graded : Graded (X := Pt K f N T) (Fil ζ c n) :=
  ⟨fun _ a => const a, fun h h' => h.add h', fun h h' => h.mul h', fun h le => h.mono le_rfl le⟩

/-- One fixed list `E` of `2 ^ A` products of coefficients serves all the members of a class. This is why the first
factors of the two-part decomposition do not depend on the lookups. -/
theorem expand {A : ℕ} (hA : (N * R + 1) ^ e ≤ 2 ^ A) :
    ∃ E : Fin (2 ^ A) → List (Fin N × Fin R), (∀ r, (E r).length ≤ e ∧ ∀ o ∈ E r, o.1.1 < n) ∧
      ∀ σ : Table (Pt K f N T), Fil ζ c n e σ →
        ∃ W : Fin (2 ^ A) → Table (Pt K f N T), (∀ r, Det ζ n (W r)) ∧ ∀ x, σ x = ∑ r, mon c (E r) x * W r x := by
  -- Give each list of at most e coefficients a number of its own.
  obtain ⟨em⟩ : Nonempty ((Fin e → Option (Fin N × Fin R)) ↪ Fin (2 ^ A)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hA)
  let g (l : List (Fin N × Fin R)) : Fin (2 ^ A) := em fun j => l[j.1]?
  have inj {l l' : List (Fin N × Fin R)} (h : l.length ≤ e) (h' : l'.length ≤ e) (q : g l = g l') : l = l' :=
    List.ext_getElem? fun i => by
      by_cases hi : i < e
      · exact congrFun (em.injective q) ⟨i, hi⟩
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  refine ⟨fun r =>
      if h : ∃ l : List (Fin N × Fin R), (l.length ≤ e ∧ ∀ o ∈ l, o.1.1 < n) ∧ g l = r then h.choose else [],
    fun r => ?_, ?_⟩
  · beta_reduce
    by_cases h : ∃ l : List (Fin N × Fin R), (l.length ≤ e ∧ ∀ o ∈ l, o.1.1 < n) ∧ g l = r
    · rw [dite_eq_left h]; exact h.choose_spec.1
    · rw [dite_eq_right h]; exact ⟨Nat.zero_le _, nofun⟩
  -- Collect the terms of σ that have the same list.
  rintro σ ⟨ι, _, t, W, ok, eq⟩
  refine ⟨fun r x => ∑ i ∈ univ.filter fun i => g (t i) = r, W i x,
    fun r x x' a b => sum_congr rfl fun i _ => (ok i).2.2 x x' a b, fun x => ?_⟩
  rw [eq, ← sum_fiberwise univ fun i => g (t i)]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have ex : ∃ l : List (Fin N × Fin R), (l.length ≤ e ∧ ∀ o ∈ l, o.1.1 < n) ∧ g l = r :=
    ⟨t i, ⟨(ok i).1, (ok i).2.1⟩, (mem_filter.1 hi).2⟩
  beta_reduce
  rw [dite_eq_left ex, inj ex.choose_spec.1.1 (ok i).1 (ex.choose_spec.2.trans (mem_filter.1 hi).2.symm)]

end Fil

end Pke.Halving.GameStep
