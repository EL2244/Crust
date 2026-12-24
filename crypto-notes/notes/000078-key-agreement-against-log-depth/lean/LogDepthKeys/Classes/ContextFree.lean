import LogDepthKeys.Classes.Halving
import LogDepthKeys.Classes.NC2
import LogDepthKeys.Security.Separation

/-!
# Context-free languages are in `NC²`

This is Ruzzo's theorem. Consider the claims that a part of a rule derives a window of the input, and weigh each by the
length of its window. There are polynomially many. A true claim about two or more letters follows from two claims about
shorter windows, as in Chomsky's normal form. So `Classes.Halving` decides them all.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Relation

variable {T : Type} {w : List T}

/-! ## Families of languages whose words split -/

section
variable {F X : Type} {n : ℕ} {L : F → Language T}

/-- `w` consists of a nonempty word of `A` and one of `B`, and all such concatenations are in `L`. -/
def SplitsIn (L A B : Language T) (w : List T) : Prop := A * B ≤ L ∧ ∃ u ∈ A, ∃ v ∈ B, u ≠ [] ∧ v ≠ [] ∧ w = u ++ v

theorem SplitsIn.mono {L L' A B : Language T} (h : SplitsIn L A B w) (hL : L ≤ L') : SplitsIn L' A B w :=
  h.imp_left (·.trans hL)

/-- All words of two or more letters split within the family. -/
def SplitsWithin (L : F → Language T) : Prop := ∀ a, ∀ w ∈ L a, 2 ≤ w.length → ∃ b c, SplitsIn (L a) (L b) (L c) w

/-- The claims that a window of the word, given by its start and its length, is in one of the languages. -/
def windowClaims (L : F → Language T) (word : X → Fin n → T) : Claims (F × Fin (n + 1) × Fin (n + 1)) X where
  holds c x := c.2.1.val + c.2.2 ≤ n ∧ ((List.ofFn (word x)).drop c.2.1).take c.2.2 ∈ L c.1
  weight c := c.2.2

theorem SplitsWithin.alwaysSplit (h : SplitsWithin L) (word : X → Fin n → T) : (windowClaims L word).AlwaysSplit := by
  rintro ⟨a, i, l⟩ x ⟨fits : i.val + l ≤ n, mem : ((List.ofFn (word x)).drop i).take l ∈ L a⟩ (long : 2 ≤ l.val)
  have length {e} (he : e ≤ l.val) : (((List.ofFn (word x)).drop i).take e).length = e := by simp; omega
  obtain ⟨b, c, sound, u, hu, v, hv, u_ne, v_ne, same⟩ := h a _ mem (by rwa [length le_rfl])
  have total : l.val = u.length + v.length := by rw [← List.length_append, ← same, length le_rfl]
  rw [total, List.take_add, List.drop_drop] at same
  obtain ⟨left, right⟩ := List.append_inj same (length (by omega))
  refine ⟨(b, i, ⟨u.length, by omega⟩), (c, ⟨i + u.length, by omega⟩, ⟨v.length, by omega⟩),
    ⟨⟨total, List.length_pos_iff.2 u_ne, List.length_pos_iff.2 v_ne⟩, fun y hb hc => ⟨fits, sound ?_⟩⟩, ?_, ?_⟩
  · exact ⟨_, hb.2, _, hc.2, by simp only [total, List.take_add, List.drop_drop]⟩
  · exact ⟨show i + u.length ≤ n by omega, by simpa only [left] using hu⟩
  · exact ⟨show i + u.length + v.length ≤ n by omega, by simpa only [right] using hv⟩

/-- A claim about a window of at most one letter is constant, or a property of that letter. -/
theorem windowClaims_light {S : Set (X → F2)} {d : ℕ} {word : X → Fin n → T}
    (letters : ∀ i (p : T → Prop), HasDepth S d (truth fun x => p (word x i))) (c : F × Fin (n + 1) × Fin (n + 1))
    (light : c.2.2.val < 2) : HasDepth S d (truth ((windowClaims L word).holds c)) := by
  obtain ⟨a, i, l, _⟩ := c
  obtain rfl | rfl : l = 0 ∨ l = 1 := Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ light)
  · exact .const (truth (fun _ : Unit => i.val ≤ n ∧ [] ∈ L a) ())
  by_cases inside : i.val < n
  · convert letters ⟨i, inside⟩ fun t => [t] ∈ L a using 3
    simp [windowClaims, List.take_one, inside]
  · exact (HasDepth.const 0).congr fun _ => ite_eq_right fun h => inside h.1

/-- The languages of a finite family whose words split are in `NC²`. Each letter is read from a block of `b` bits. -/
theorem SplitsWithin.mem_NC_two [Finite F] (h : SplitsWithin L) (a : F) {b : ℕ} (letter : Str b → T) {ℓ : ℕ → ℕ}
    (hℓ : ∀ n, ℓ n ≤ n * b) (block : ∀ {n}, Fin n × Fin b → Fin (ℓ n)) :
    Family.mk ℓ (fun _ => truth fun x => (List.ofFn fun i => letter fun j => x (block (i, j))) ∈ L a) ∈
      Family.NC 2 := by
  have := Fintype.ofFinite F
  have large : ∀ᶠ n : ℕ in atTop,
      n ≤ n ^ 3 ∧ n * b ≤ n ^ 3 ∧ Fintype.card F * ((n + 1) * (n + 1)) ≤ n ^ 3 ∧ 2 ^ (2 * b) ≤ n ^ 3 := by growth
  refine Family.mem_NC_two 3 33 (large.mono fun n ⟨short, inputs, few, shallow⟩ k hk room =>
    ⟨(hℓ n).trans (inputs.trans room), ?_⟩)
  let word (x : Str (ℓ n)) (i : Fin n) : T := letter fun j => x (block (i, j))
  have letters (i) (p : T → Prop) : HasDepth (coords _) k (truth fun x => p (word x i)) :=
    ((hasDepth_table (truth fun y => p (letter y))).apply (e := 0) fun j => .coord (block (i, j))).mono
      (by simpa using (Nat.pow_le_pow_iff_right one_lt_two).1 (shallow.trans room))
  simpa [windowClaims, List.take_of_length_le] using (h.alwaysSplit word).circ (x := (a, 0, Fin.last n)) hk
    (by simpa using few.trans room) (windowClaims_light letters) (short.trans room)

end

/-! ## Parse trees -/

/-- `Parses G σ w`: the word `w` is read off a forest of parse trees whose roots are the symbols `σ`. -/
inductive Parses (G : ContextFreeGrammar T) : List (Symbol T G.NT) → List T → Prop
  | nil : Parses G [] []
  | letter {σ : List (Symbol T G.NT)} {w : List T} (t : T) : Parses G σ w → Parses G (.terminal t :: σ) (t :: w)
  | rule {A : G.NT} {body σ : List (Symbol T G.NT)} {u v : List T} :
      ⟨A, body⟩ ∈ G.rules → Parses G body u → Parses G σ v → Parses G (.nonterminal A :: σ) (u ++ v)

variable {G : ContextFreeGrammar T} {σ τ : List (Symbol T G.NT)}

theorem Parses.of_append (h : Parses G (σ ++ τ) w) : ∃ u v, Parses G σ u ∧ Parses G τ v ∧ w = u ++ v := by
  induction σ generalizing w with
  | nil => exact ⟨[], w, .nil, h, rfl⟩
  | cons _ σ ih =>
    obtain _ | ⟨t, rest⟩ | ⟨mem, tree, rest⟩ := h <;> obtain ⟨u, v, hu, hv, rfl⟩ := ih rest
    exacts [⟨_, v, hu.letter t, hv, rfl⟩, ⟨_, v, .rule mem tree hu, hv, (List.append_assoc ..).symm⟩]

theorem Parses.of_produces (h : Parses G τ w) (step : G.Produces σ τ) : Parses G σ w := by
  obtain ⟨r, mem, rewrites⟩ := step
  induction rewrites generalizing w with
  | head =>
    obtain ⟨u, v, hu, hv, rfl⟩ := h.of_append
    exact .rule mem hu hv
  | cons _ _ ih =>
    obtain _ | ⟨t, rest⟩ | ⟨mem, tree, rest⟩ := h
    exacts [(ih rest).letter t, .rule mem tree (ih rest)]

/-- A word has a parse tree exactly if it can be derived. -/
theorem parses_iff_derives : Parses G σ w ↔ G.Derives σ (w.map .terminal) := by
  constructor <;> intro h
  · induction h with
    | nil => rfl
    | letter t _ ih => exact ih.append_left [.terminal t]
    | rule mem _ _ first second =>
      rw [List.map_append]
      exact .head ⟨_, mem, .head _⟩ ((first.append_right _).trans (second.append_left _))
  · induction h using ReflTransGen.head_induction_on with
    | refl => exact w.rec .nil fun t _ => .letter t
    | head step _ ih => exact ih.of_produces step

/-! ## The words of a grammar split -/

/-- The start symbol, and the parts of the bodies of the rules. -/
def parts (G : ContextFreeGrammar T) : Set (List (Symbol T G.NT)) :=
  {σ | σ.Sublist (.nonterminal G.initial :: G.rules.toList.flatMap (·.output))}

instance : Finite (parts G) := ((List.finite_toSet _).subset fun _ => List.mem_sublists.2).to_subtype

/-- Go down the forest to the first place where the word is divided into two nonempty parts. -/
theorem splitsWithin_parses (G : ContextFreeGrammar T) : SplitsWithin fun σ : parts G => {w | Parses G σ w} := by
  rintro ⟨σ, hσ⟩ w (h : Parses G σ w) long
  induction h with
  | nil => exact absurd long (by simp)
  | @letter σ v t hv _ =>
    refine ⟨⟨[.terminal t], .trans (by simp) hσ⟩, ⟨σ, .trans (by simp) hσ⟩, ?_, [t], .letter t .nil, v, hv, by simp, ?_,
      rfl⟩
    · rintro _ ⟨_, _ | ⟨_, ⟨⟩⟩, v, hv, rfl⟩
      exact .letter t hv
    · rintro rfl
      exact absurd long (by simp)
  | @rule A body σ u v mem hu hv first second =>
    have head : body ∈ parts G :=
      .cons _ (List.sublist_flatten_of_mem (List.mem_map.2 ⟨_, Finset.mem_toList.2 mem, rfl⟩))
    have tail : σ ∈ parts G := .trans (by simp) hσ
    obtain rfl | u_ne := eq_or_ne u []
    · obtain ⟨b, c, splits⟩ := second tail long
      exact ⟨b, c, splits.mono fun _ => .rule mem hu⟩
    obtain rfl | v_ne := eq_or_ne v []
    · rw [List.append_nil] at long ⊢
      obtain ⟨b, c, splits⟩ := first head long
      exact ⟨b, c, splits.mono fun u hu => u.append_nil ▸ .rule mem hu hv⟩
    exact ⟨⟨body, head⟩, ⟨σ, tail⟩, Set.image2_subset_iff.2 fun _ hu _ hv => .rule mem hu hv,
      u, hu, v, hv, u_ne, v_ne, rfl⟩

/-- A context-free language belongs to a finite family whose words split. -/
theorem exists_splitsWithin {L : Language T} (h : L.IsContextFree) :
    ∃ (F : Type) (_ : Finite F) (family : F → Language T) (a : F), SplitsWithin family ∧ family a = L := by
  obtain ⟨G, rfl⟩ := h
  exact ⟨parts G, inferInstance, _, ⟨[.nonterminal G.initial], by simp [parts]⟩, splitsWithin_parses G,
    Language.ext fun _ => parses_iff_derives⟩

theorem context_free_example : ContextFreeExample := by
  classical
  intro L contextFree
  have mem : L ∈ NC 2 := by
    rw [mem_NC_iff, Nat.cast_ofNat]
    obtain ⟨F, _, family, a, splits, rfl⟩ := exists_splitsWithin contextFree
    convert splits.mem_NC_two a (fun y : Str 1 => F2.toBool (y 0)) (ℓ := fun n => n) (by simp) Prod.fst using 3
    exact funext fun x => if_congr decide_eq_true_iff rfl rfl
  exact ⟨mem, fun outside equal => outside (equal ▸ Set.mem_iUnion.2 ⟨2, mem⟩)⟩

theorem context_free_any_alphabet : ContextFreeAnyAlphabet := by
  intro T L contextFree k letter
  have mem : Family.ofLanguage L letter ∈ Family.NC 2 := by
    obtain ⟨F, _, family, a, splits, rfl⟩ := exists_splitsWithin contextFree
    exact splits.mem_NC_two a letter (fun _ => le_rfl) finProdFinEquiv
  exact ⟨mem, fun outside => (just_too_deep 2 one_lt_two).2 fun collapse => outside (collapse mem)⟩

end LogDepthKeys
