import RangeAvoidance.Layers.Packed

/-!
# Building computations in layers

A local rule can be applied polynomially many times, and computations in layers can be run one after another or side by
side. Throughout, `hh` says that the dimension of the cube is known.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

section
variable {h : ℕ} {σ τ : Type}

@[simp] theorem neighbour_none (a : Str h) : neighbour a none = a := by funext i; simp [neighbour]

@[simp] theorem around_none (T : Str h → σ) (a : Str h) : around T a none = T a := by simp [around]

/-- A map of entries that turns one rule into another does the same for their layers. -/
theorem map_layer (φ : σ → τ) {rule : ℕ → Str h → Around h σ → σ} (rule' : ℕ → Str h → Around h τ → τ) (T : Str h → σ)
    {n : ℕ} (same : ∀ l < n, ∀ a v, φ (rule l a v) = rule' l a fun j => φ (v j)) (a : Str h) :
    φ (layer rule T n a) = layer rule' (fun a => φ (T a)) n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    exact (same n n.lt_succ_self a _).trans (congrArg _ (funext fun j => ih (fun l hl => same l (by omega)) _))

theorem layer_add (rule : ℕ → Str h → Around h σ → σ) (T : Str h → σ) (m n : ℕ) :
    layer rule T (m + n) = layer (fun l => rule (m + l)) (layer rule T m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, layer, layer, ih]

/-- The rule that changes nothing after the layer number `n`. -/
def stopAt (n : ℕ) (rule : ℕ → Str h → Around h σ → σ) (l : ℕ) (a : Str h) (v : Around h σ) : σ :=
  if l < n then rule l a v else v none

theorem layer_stopAt (rule : ℕ → Str h → Around h σ → σ) (T : Str h → σ) {n l : ℕ} (le : n ≤ l) (a : Str h) :
    layer (stopAt n rule) T l a = layer rule T n a := by
  induction le with
  | refl => exact map_layer id rule T (fun l hl _ _ => ite_eq_left hl) a
  | step le ih => rw [← ih, layer]; simp [stopAt, Nat.not_lt.2 le]

end

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {h : α → ℕ} {β γ δ σ ι : α → Type} [∀ p, Coded (β p)]
  [∀ p, Coded (γ p)] [∀ p, Coded (δ p)] [∀ p, Coded (σ p)] [∀ p, Coded (ι p)]
  {F F' : ∀ p, (Str (h p) → β p) → Str (h p) → γ p}

theorem Layers.Efficient.pull {L : ∀ p, Layers (h p) (β p)} (hL : Layers.Efficient e L) (φ : α' → α)
    (hφ : PTree e' fun p => e (φ p)) : Layers.Efficient e' fun p => L (φ p) :=
  ⟨hL.width.pull φ hφ, hL.depth.pull φ hφ, hL.start.pull _ (hφ.ext_map β),
    hL.rule.pull _ (hφ.ext_map fun p => ℕ × Str (h p) × Around (h p) (Str (L p).width))⟩

namespace InLayers

theorem congr (hF : InLayers e F) (eq : ∀ p T a, F' p T a = F p T a) : InLayers e F' :=
  let ⟨L, finish, hL, hfinish, right⟩ := hF
  ⟨L, finish, hL, hfinish, fun p T a => (right p T a).trans (eq p T a).symm⟩

theorem pull (hF : InLayers e F) (φ : α' → α) (hφ : PTree e' fun p => e (φ p)) : InLayers e' fun p => F (φ p) :=
  let ⟨L, finish, hL, hfinish, right⟩ := hF
  ⟨fun p => L (φ p), fun p => finish (φ p), hL.pull φ hφ, hfinish.pull _ (hφ.ext_map fun p => Str (L p).width),
    fun p => right (φ p)⟩

/-- A map applied to each entry of the result. -/
theorem map (hF : InLayers e F) (g : ∀ p, γ p → δ p) (hg : PTime (ext e γ) fun x => g x.1 x.2) :
    InLayers e fun p T a => g p (F p T a) :=
  let ⟨L, finish, hL, hfinish, right⟩ := hF
  ⟨L, fun p s => g p (finish p s), hL, hg.substAlong (f := g) Sigma.fst ptree_ext hfinish, fun p T a => congrArg _ (right p T a)⟩

/-- A map applied to each entry of the input. -/
theorem comap (hF : InLayers e F) (g : ∀ p, δ p → β p) (hg : PTime (ext e δ) fun x => g x.1 x.2) :
    InLayers e fun p (T : Str (h p) → δ p) => F p fun a => g p (T a) :=
  let ⟨L, finish, hL, hfinish, right⟩ := hF
  ⟨fun p => ⟨(L p).width, (L p).depth, fun x => (L p).start (g p x), (L p).rule⟩, finish,
    ⟨hL.width, hL.depth, PTime.substAlong (f := fun p => (L p).start) hL.start Sigma.fst ptree_ext hg, hL.rule⟩, hfinish,
    fun p _ => right p _⟩

/-- A local rule applied `n p` times. -/
theorem iterate {n : α → ℕ} (hh : PTime e h) (hσ : Packed e σ) (hn : PTime e n)
    (rule : ∀ p, ℕ → Str (h p) → Around (h p) (σ p) → σ p)
    (hrule : PTime (ext e fun p => ℕ × Str (h p) × Around (h p) (σ p)) fun x => rule x.1 x.2.1 x.2.2.1 x.2.2.2) :
    InLayers e fun p T => layer (rule p) T (n p) := by
  obtain ⟨w, pack, unpack, hw, hpack, hunpack, right⟩ := hσ
  refine ⟨fun p => ⟨w p, n p, pack p, fun l a v => pack p (rule p l a fun j => unpack p (v j))⟩, unpack,
    ⟨hw, hn, hpack, by dsimp only; ptime⟩, hunpack, fun p T a => ?_⟩
  refine (map_layer (unpack p) (rule p) _ (fun _ _ _ _ => right p _) a).trans ?_
  simp only [right]

theorem id (hh : PTime e h) (hβ : Packed e β) : InLayers e fun p (T : Str (h p) → β p) => T :=
  iterate hh hβ (.const 0) (fun _ _ _ v => v none) (by ptime)

/-- A single layer. -/
theorem of_local (hh : PTime e h) (hβ : Packed e β) (f : ∀ p, Str (h p) → Around (h p) (β p) → γ p)
    (hf : PTime (ext e fun p => Str (h p) × Around (h p) (β p)) fun x => f x.1 x.2.1 x.2.2) :
    InLayers e fun p T a => f p a (around T a) :=
  ((iterate (σ := fun p => Str (h p) × Around (h p) (β p)) hh (by ptime) (.const 1)
    (fun _ _ a v => (a, fun j => (v j).2 none)) (by ptime)).comap (δ := β) (fun _ x => (fun _ => 0, fun _ => x))
      (by ptime)).map (fun p x => f p x.1 x.2) hf

/-- One computation after another. -/
theorem andThen {G : ∀ p, (Str (h p) → γ p) → Str (h p) → δ p} (hF : InLayers e F) (hG : InLayers e G) (hh : PTime e h) :
    InLayers e fun p T => G p (F p T) := by
  obtain ⟨L, finish, ⟨_, _, _, _⟩, _, right⟩ := hF
  obtain ⟨M, finish', ⟨_, _, _, _⟩, _, right'⟩ := hG
  let ready p (s : Str (L p).width) := (s, (M p).start (finish p s))
  let rule p l a (v : Around (h p) (Str (L p).width × Str (M p).width)) :=
    if l < (L p).depth then ready p ((L p).rule l a fun j => (v j).1)
    else ((v none).1, (M p).rule (l - (L p).depth) a fun j => (v j).2)
  refine (((iterate (n := fun p => (L p).depth + (M p).depth) hh (by ptime) (by ptime) rule
    (by dsimp only [rule, ready]; ptime)).comap (δ := β) (fun p x => ready p ((L p).start x))
      (by dsimp only [ready]; ptime)).map (fun p x => finish' p x.2) (by ptime)).congr fun p T a => ?_
  rw [layer_add, map_layer Prod.snd (M p).rule _ (fun l _ _ _ => by simp [rule]), ← right']
  refine congrArg (fun S => finish' p (layer _ S _ a)) (funext fun a => ?_)
  rw [← map_layer (ready p) (rule := (L p).rule) (rule p) _ (fun l hl _ _ => (ite_eq_left hl).symm), ← right]
  rfl

/-- A further layer that looks at the result of a computation. -/
theorem thenLocal (hF : InLayers e F) (hh : PTime e h) (f : ∀ p, Str (h p) → Around (h p) (γ p) → δ p)
    (hf : PTime (ext e fun p => Str (h p) × Around (h p) (γ p)) fun x => f x.1 x.2.1 x.2.2) :
    InLayers e fun p T a => f p a (around (F p T) a) := by
  obtain ⟨L, finish, hL, _, right⟩ := hF
  have := hL.width
  have last : InLayers e fun p T => (L p).run T (L p).depth := ⟨L, fun _ s => s, hL, .var, fun _ _ _ => rfl⟩
  exact (last.andThen (of_local hh (by ptime) (fun p a v => f p a fun j => finish p (v j)) (by ptime)) hh).congr
    fun p T a => congrArg _ (funext fun j => (right p T _).symm)

/-- Two computations side by side. -/
theorem pair {G : ∀ p, (Str (h p) → β p) → Str (h p) → δ p} (hF : InLayers e F) (hG : InLayers e G) (hh : PTime e h) :
    InLayers e fun p T a => (F p T a, G p T a) := by
  obtain ⟨L, finish, ⟨_, _, _, _⟩, _, right⟩ := hF
  obtain ⟨M, finish', ⟨_, _, _, _⟩, _, right'⟩ := hG
  refine (((iterate (σ := fun p => Str (L p).width × Str (M p).width) (n := fun p => (L p).depth + (M p).depth) hh
    (by ptime) (by ptime) (fun p l a v =>
      (stopAt (L p).depth (L p).rule l a fun j => (v j).1, stopAt (M p).depth (M p).rule l a fun j => (v j).2))
    (by dsimp only [stopAt]; ptime)).comap (δ := β) (fun p x => ((L p).start x, (M p).start x)) (by ptime)).map
      (fun p x => (finish p x.1, finish' p x.2)) (by ptime)).congr fun p T a => ?_
  rw [map_layer Prod.fst (stopAt (L p).depth (L p).rule) _ fun _ _ _ _ => rfl,
    map_layer Prod.snd (stopAt (M p).depth (M p).rule) _ fun _ _ _ _ => rfl,
    layer_stopAt _ _ (Nat.le_add_right _ _), layer_stopAt _ _ (Nat.le_add_left _ _), ← right, ← right']
  rfl

variable [∀ p, Finite (ι p)]

/-- Polynomially many computations side by side. -/
theorem pi {F : ∀ p, ι p → (Str (h p) → β p) → Str (h p) → γ p}
    (hF : InLayers (ext e ι) (h := fun x => h x.1) (β := fun x => β x.1) (γ := fun x => γ x.1) fun x => F x.1 x.2)
    (hh : PTime e h) (hι : Listed e ι) : InLayers e fun p T a i => F p i T a := by
  obtain ⟨w, n, start, rule, finish, _, _, _, _, _, right⟩ : ∃ (w n : ∀ p, ι p → ℕ) (start : ∀ p i, β p → Str (w p i))
      (rule : ∀ p i, ℕ → Str (h p) → Around (h p) (Str (w p i)) → Str (w p i)) (finish : ∀ p i, Str (w p i) → γ p),
      PTime (ext e ι) (fun x => w x.1 x.2) ∧ PTime (ext e ι) (fun x => n x.1 x.2) ∧
      PTime (ext (ext e ι) fun x => β x.1) (fun x => start x.1.1 x.1.2 x.2) ∧
      PTime (ext (ext e ι) fun x => ℕ × Str (h x.1) × Around (h x.1) (Str (w x.1 x.2)))
        (fun x => rule x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) ∧
      PTime (ext (ext e ι) fun x => Str (w x.1 x.2)) (fun x => finish x.1.1 x.1.2 x.2) ∧
      ∀ p i T a, finish p i (layer (rule p i) (fun a => start p i (T a)) (n p i) a) = F p i T a :=
    let ⟨L, finish, hL, hfinish, right⟩ := hF
    ⟨fun p i => (L ⟨p, i⟩).width, fun p i => (L ⟨p, i⟩).depth, fun p i => (L ⟨p, i⟩).start, fun p i => (L ⟨p, i⟩).rule,
      fun p i => finish ⟨p, i⟩, hL.width, hL.depth, hL.start, hL.rule, hfinish, fun p i => right ⟨p, i⟩⟩
  have (p : α) := Fintype.ofFinite (ι p)
  refine (((iterate (σ := fun p => ∀ i, Str (w p i)) (n := fun p => ∑ i, n p i) hh (by ptime) (by ptime)
    (fun p l a v i => stopAt (n p i) (rule p i) l a fun j => v j i) (by dsimp only [stopAt]; ptime)).comap (δ := β)
      (fun p x i => start p i x) (by ptime)).map (fun p x i => finish p i (x i)) (by ptime)).congr
        fun p T a => funext fun i => ?_
  rw [← right, ← layer_stopAt _ _ (Finset.single_le_sum (f := n p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]
  exact congrArg _ (map_layer (fun x : ∀ i, Str (w p i) => x i) (stopAt (n p i) (rule p i)) (fun a i => start p i (T a))
    (fun _ _ _ _ => rfl) a).symm

/-- The same computation on each component of the input. -/
theorem each (hF : InLayers e F) (hh : PTime e h) (hι : Listed e ι) :
    InLayers e fun p (T : Str (h p) → ι p → β p) a i => F p (fun a => T a i) a :=
  pi (F := fun p i (T : Str (h p) → ι p → β p) => F p fun a => T a i)
    ((hF.pull (e' := ext e ι) Sigma.fst ptree_ext).comap (δ := fun x => ι x.1 → β x.1) (fun x y => y x.2) (by ptime)) hh hι

end InLayers

end RangeAvoidance
