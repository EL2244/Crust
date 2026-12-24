import SumOfPermutations.Programming.Trees

/-!
# What a program can do in constant time

One program has to serve many groups, so types and functions here come in families, indexed by `ι`. A family of
functions is `Elementary` if one program computes them all without a query or a pass through a loop, and a family of
random functions is then `Drawable`.
-/

noncomputable section
namespace SumOfPermutations

/-- The groups and the sets of keys over which one program has to work. -/
class Family (ι : Type 1) where
  G : ι → Type
  K : ι → Type
  [addGroup : ∀ i, AddGroup (G i)]
  [fintype : ∀ i, Fintype (G i)]

attribute [instance_reducible, instance] Family.addGroup Family.fintype
open Family (G K)
variable {ι : Type 1} [Family ι]

/-- A way to write the elements of each `A i` as values of one shape. -/
class Data (A : ι → Type) where
  shape : Shape
  write : ∀ i, A i → shape.Value (G i) (K i)

/-- A finite type that is fixed with the program. -/
class Choice (α : Type) : Prop where
  finite : Finite α

instance : Choice Unit := ⟨inferInstance⟩
instance : Choice Bool := ⟨inferInstance⟩
instance (n : ℕ) : Choice (Fin n) := ⟨inferInstance⟩
instance : Choice (ZMod 2) := ⟨inferInstance⟩

variable {A B C : ι → Type} [Data A] [Data B] [Data C] {α β : Type} [Choice α] [Choice β]

namespace Data

instance nat : Data fun _ : ι => ℕ := ⟨number, fun _ a => a⟩
instance element : Data fun i : ι => G i := ⟨.word .element, fun _ a => a⟩
instance key : Data fun i : ι => K i := ⟨.word .key, fun _ a => a⟩
instance choice : Data fun _ : ι => α := ⟨@Shape.choice α Choice.finite, fun _ a => a⟩
instance pair : Data fun i => A i × B i := ⟨shape A ⊗ shape B, fun i a => (write i a.1, write i a.2)⟩
instance byNumber : Data fun i => ℕ → A i := ⟨.table .number (shape A), fun i t a => write i (t a)⟩
instance byElement : Data fun i => G i → A i := ⟨.table .element (shape A), fun i t a => write i (t a)⟩
instance byKey : Data fun i => K i → A i := ⟨.table .key (shape A), fun i t a => write i (t a)⟩

/-- Write `a` as `code i a` is written. -/
@[instance_reducible] def via {D : ι → Type} (code : ∀ i, D i → A i) : Data D := ⟨shape A, fun i a => write i (code i a)⟩

end Data

open Data

/-- One program draws from `f i a` in constant time. -/
structure Drawable (f : ∀ i, A i → Law (B i)) : Prop where
  program : ∀ X Y, ∃ p : Program X Y (shape A) (shape B), ∀ i a (σ : Type) (O : Proc.Oracle _ _ σ) clock φ,
    (p.toProc (G i) (K i) (write i a)).mean O clock φ = fun s => (f i a).ex fun b => φ (write i b) s

/-- One program computes `f i a` in constant time. -/
structure Elementary (f : ∀ i, A i → B i) : Prop where
  pure : Drawable fun i a => Law.pure (f i a)

namespace Drawable
variable {μ ν : ∀ i, A i → Law (B i)}

theorem congr (h : Drawable μ) (same : ∀ i a, ν i a = μ i a) : Drawable ν := by rwa [funext₂ same]

theorem operation (o : Operation (shape A) (shape B)) (h : ∀ i a, o.run (G i) (K i) (write i a) = (μ i a).map (write i)) :
    Drawable μ :=
  ⟨fun _ _ => ⟨.operation o, by simp [Program.toProc, h]⟩⟩

theorem bind {k : ∀ i, A i → B i → Law (C i)} (h : Drawable μ) (next : Drawable fun i (p : A i × B i) => k i p.1 p.2) :
    Drawable fun i a => (μ i a).bind (k i a) := ⟨fun X Y => by
  obtain ⟨p, hp⟩ := h.program X Y
  obtain ⟨p', hp'⟩ := next.program X Y
  refine ⟨.andThen (.both (.operation .copy) p) p', fun i a σ O clock φ => ?_⟩
  simp only [Program.toProc, Proc.mean_bind, Proc.mean_sample, Proc.mean_pure, Operation.run, Law.pure_eq, Law.ex_pure, hp]
  exact funext fun s => Law.ex_congr _ fun b => congrFun (hp' i (a, b) σ O clock φ) s⟩

/-- Branch on one of finitely many alternatives. -/
theorem switch {test : ∀ i, A i → α} {branch : α → ∀ i, A i → Law (B i)} (h : Elementary test)
    (each : ∀ c, Drawable (branch c)) : Drawable fun i a => branch (test i a) i a := ⟨fun X Y => by
  obtain ⟨p, hp⟩ := h.pure.program X Y
  choose p' hp' using fun c => (each c).program X Y
  have := Choice.finite (α := α)
  exact ⟨.switch p p', fun i a σ O clock φ => (Proc.mean_bind _ _).trans ((hp ..).trans (hp' ..))⟩⟩

end Drawable

namespace Elementary
variable {f f' : ∀ i, A i → B i} {g : ∀ i, A i → C i}

theorem congr (h : Elementary f) (same : ∀ i a, f' i a = f i a) : Elementary f' := by rwa [funext₂ same]

theorem operation (f : ∀ i, A i → B i) (o : Operation (shape A) (shape B))
    (h : ∀ i a, o.run (G i) (K i) (write i a) = .pure (write i (f i a)) := by intros; rfl) : Elementary f := ⟨.operation o h⟩

theorem _root_.SumOfPermutations.Drawable.comp {μ : ∀ i, B i → Law (C i)} (h : Drawable μ) (hf : Elementary f) :
    Drawable fun i a => μ i (f i a) := ⟨fun X Y => by
  obtain ⟨p, hp⟩ := hf.pure.program X Y
  obtain ⟨p', hp'⟩ := h.program X Y
  exact ⟨.andThen p p', by simp [Program.toProc, hp, hp']⟩⟩

theorem comp {g : ∀ i, B i → C i} (h : Elementary g) (hf : Elementary f) : Elementary fun i a => g i (f i a) := ⟨h.pure.comp hf⟩

protected theorem id : Elementary fun i (a : A i) => a := operation _ .copy

theorem fst {p : ∀ i, A i → B i × C i} (h : Elementary p) : Elementary fun i a => (p i a).1 :=
  (operation (fun i (p : B i × C i) => p.1) .first).comp h

theorem snd {p : ∀ i, A i → B i × C i} (h : Elementary p) : Elementary fun i a => (p i a).2 :=
  (operation (fun i (p : B i × C i) => p.2) .second).comp h

theorem pair (hf : Elementary f) (hg : Elementary g) : Elementary fun i a => (f i a, g i a) := ⟨⟨fun X Y => by
  obtain ⟨p, hp⟩ := hf.pure.program X Y
  obtain ⟨p', hp'⟩ := hg.pure.program X Y
  refine ⟨.both p p', fun i a σ O clock φ => (Proc.mean_bind _ _).trans ((hp ..).trans ?_)⟩
  exact (Proc.mean_bind _ _).trans (hp' ..)⟩⟩

/-- A value that is written by way of `code` can be read as its code. -/
theorem decode {D : ι → Type} (code : ∀ i, D i → B i) {d : ∀ i, A i → D i} (h : @Elementary ι _ A D _ (via code) d) :
    Elementary fun i a => code i (d i a) :=
  letI := via code; ⟨⟨h.pure.program⟩⟩

/-- To compute such a value, compute its code. -/
theorem encode {D : ι → Type} (code : ∀ i, D i → B i) {d : ∀ i, A i → D i} (h : Elementary fun i a => code i (d i a)) :
    @Elementary ι _ A D _ (via code) d :=
  letI := via code; ⟨⟨h.pure.program⟩⟩

/-! ## Alternatives -/

theorem const (c : α) : Elementary fun i (_ : A i) => c := operation _ (@Operation.constant _ α Choice.finite c)

theorem switch {test : ∀ i, A i → α} {branch : α → ∀ i, A i → B i} (h : Elementary test) (each : ∀ c, Elementary (branch c)) :
    Elementary fun i a => branch (test i a) i a := ⟨.switch h fun c => (each c).pure⟩

variable {c c' : ∀ i, A i → α} {b b' : ∀ i, A i → Bool}

/-- Any function of two alternatives. -/
theorem finite (op : α → α → β) (h : Elementary c) (h' : Elementary c') : Elementary fun i a => op (c i a) (c' i a) :=
  h.switch fun x => h'.switch fun y => const (op x y)

protected theorem not (h : Elementary b) : Elementary fun i a => !b i a := h.switch fun x => const (!x)
protected theorem and (h : Elementary b) (h' : Elementary b') : Elementary fun i a => b i a && b' i a := finite _ h h'
protected theorem or (h : Elementary b) (h' : Elementary b') : Elementary fun i a => b i a || b' i a := finite _ h h'

theorem same {dec : ∀ i a, Decidable (c i a = c' i a)} (h : Elementary c) (h' : Elementary c') :
    Elementary fun i a => @decide (c i a = c' i a) (dec i a) :=
  (finite (fun x y => @decide (x = y) (Classical.dec _)) h h').congr (by simp)

theorem _root_.SumOfPermutations.Drawable.ite {P : ∀ i, A i → Prop} {dec : ∀ i a, Decidable (P i a)}
    {μ ν : ∀ i, A i → Law (B i)} (h : Elementary fun i a => decide (P i a)) (yes : Drawable μ) (no : Drawable ν) :
    Drawable fun i a => if P i a then μ i a else ν i a :=
  (Drawable.switch (branch := fun c => cond c μ ν) h (Bool.rec no yes)).congr fun i a => by split_ifs <;> simp [*]

protected theorem ite {P : ∀ i, A i → Prop} {dec : ∀ i a, Decidable (P i a)} (h : Elementary fun i a => decide (P i a))
    (yes : Elementary f) (no : Elementary f') : Elementary fun i a => if P i a then f i a else f' i a :=
  ⟨(Drawable.ite h yes.pure no.pure).congr fun _ _ => apply_ite _ _ _ _⟩

/-! ## Numbers -/

variable {m n : ∀ i, A i → ℕ}

theorem numeral (x y z : ℕ) :
    Elementary fun i (_ : A i) => x * Fintype.card (G i) + y * Nat.log 2 (Fintype.card (G i)) + z :=
  operation _ (.numeral x y z)

theorem nat (z : ℕ) : Elementary fun i (_ : A i) => z := (numeral 0 0 z).congr (by simp)
theorem card : Elementary fun i (_ : A i) => Fintype.card (G i) := (numeral 1 0 0).congr (by simp)
theorem log : Elementary fun i (_ : A i) => Nat.log 2 (Fintype.card (G i)) := (numeral 0 1 0).congr (by simp)

theorem add_const (z : ℕ) (h : Elementary n) : Elementary fun i a => n i a + z := by
  induction z with
  | zero => exact h
  | succ z ih => exact (operation (fun (_ : ι) (n : ℕ) => n + 1) .increment).comp ih

theorem sub (hm : Elementary m) (hn : Elementary n) : Elementary fun i a => m i a - n i a :=
  (operation (fun (_ : ι) (p : ℕ × ℕ) => p.1 - p.2) .subtract).comp (hm.pair hn)

theorem div (hm : Elementary m) (hn : Elementary n) : Elementary fun i a => m i a / n i a :=
  (operation (fun (_ : ι) (p : ℕ × ℕ) => p.1 / p.2) .divide).comp (hm.pair hn)

theorem lt (hm : Elementary m) (hn : Elementary n) : Elementary fun i a => decide (m i a < n i a) :=
  (operation (fun (_ : ι) (p : ℕ × ℕ) => decide (p.1 < p.2)) .less).comp (hm.pair hn)

/-! ## Tables -/

variable {x y : ∀ i, A i → G i} {k : ∀ i, A i → K i}

theorem newByNumber (h : Elementary f) : Elementary fun i a (_ : ℕ) => f i a :=
  (operation (fun i (b : B i) (_ : ℕ) => b) .newTable).comp h

theorem newByElement (h : Elementary f) : Elementary fun i a (_ : G i) => f i a :=
  (operation (fun i (b : B i) (_ : G i) => b) .newTable).comp h

theorem newByKey (h : Elementary f) : Elementary fun i a (_ : K i) => f i a :=
  (operation (fun i (b : B i) (_ : K i) => b) .newTable).comp h

theorem readNumber {t : ∀ i, A i → ℕ → B i} (ht : Elementary t) (h : Elementary n) : Elementary fun i a => t i a (n i a) :=
  (operation (fun i (p : (ℕ → B i) × ℕ) => p.1 p.2) .read).comp (ht.pair h)

theorem readElement {t : ∀ i, A i → G i → B i} (ht : Elementary t) (h : Elementary x) : Elementary fun i a => t i a (x i a) :=
  (operation (fun i (p : (G i → B i) × G i) => p.1 p.2) .read).comp (ht.pair h)

theorem readKey {t : ∀ i, A i → K i → B i} (ht : Elementary t) (h : Elementary k) : Elementary fun i a => t i a (k i a) :=
  (operation (fun i (p : (K i → B i) × K i) => p.1 p.2) .read).comp (ht.pair h)

private theorem write_update {W D V : Type} {dec dec' : DecidableEq W} (w : D → V) (t : W → D) (a : W) (d : D) :
    Law.pure (@Function.update _ _ dec (fun x => w (t x)) a (w d)) = .pure fun x => w (@Function.update _ _ dec' t a d x) := by
  obtain rfl := Subsingleton.elim dec dec'
  exact congrArg _ (Function.comp_update w t a d).symm

theorem writeNumber {t : ∀ i, A i → ℕ → B i} (ht : Elementary t) (h : Elementary n) (hf : Elementary f) :
    Elementary fun i a => Function.update (t i a) (n i a) (f i a) :=
  (operation (fun i (p : (ℕ → B i) × ℕ × B i) => Function.update p.1 p.2.1 p.2.2) .write
    fun i p => write_update (write i) p.1 p.2.1 p.2.2).comp (ht.pair (h.pair hf))

theorem writeElement {dec : ∀ i : ι, DecidableEq (G i)} {t : ∀ i, A i → G i → B i} (ht : Elementary t) (h : Elementary x)
    (hf : Elementary f) : Elementary fun i a => Function.update (t i a) (x i a) (f i a) :=
  (operation (fun i (p : (G i → B i) × G i × B i) => Function.update p.1 p.2.1 p.2.2) .write
    fun i p => write_update (write i) p.1 p.2.1 p.2.2).comp (ht.pair (h.pair hf))

theorem writeKey {dec : ∀ i : ι, DecidableEq (K i)} {t : ∀ i, A i → K i → B i} (ht : Elementary t) (h : Elementary k)
    (hf : Elementary f) : Elementary fun i a => Function.update (t i a) (k i a) (f i a) :=
  (operation (fun i (p : (K i → B i) × K i × B i) => Function.update p.1 p.2.1 p.2.2) .write
    fun i p => write_update (write i) p.1 p.2.1 p.2.2).comp (ht.pair (h.pair hf))

/-! ## Group elements -/

theorem zero : Elementary fun i (_ : A i) => (0 : G i) := operation _ .zero

theorem add (hx : Elementary x) (hy : Elementary y) : Elementary fun i a => x i a + y i a :=
  (operation (fun i (p : G i × G i) => p.1 + p.2) .add).comp (hx.pair hy)

theorem neg (hx : Elementary x) : Elementary fun i a => -x i a := (operation (fun i (x : G i) => -x) .negate).comp hx

/-- To compare two elements, mark one in an empty table and look up the other. -/
theorem sameElement {dec : ∀ i a, Decidable (x i a = y i a)} (hx : Elementary x) (hy : Elementary y) :
    Elementary fun i a => @decide (x i a = y i a) (dec i a) :=
  (((const false).newByElement.writeElement (dec := fun _ => Classical.decEq _) hy (const true)).readElement hx).congr
    fun i a => by by_cases h : x i a = y i a <;> simp [Function.update, h]

end Elementary

/-! ## Random draws -/

namespace Drawable
variable {m n : ∀ i, A i → ℕ}

theorem map {μ : ∀ i, A i → Law (B i)} {f : ∀ i, A i → B i → C i} (h : Drawable μ)
    (hf : Elementary fun i (p : A i × B i) => f i p.1 p.2) : Drawable fun i a => (μ i a).map (f i a) :=
  h.bind (k := fun i a b => .pure (f i a b)) hf.pure

theorem element : Drawable fun i (_ : A i) => unif (G i) := operation .randomElement fun _ _ => rfl

theorem upTo (h : Elementary n) : Drawable fun i a => law fun j : Fin (n i a + 1) => j.val :=
  (operation (μ := fun (_ : ι) (n : ℕ) => law fun j : Fin (n + 1) => j.val) .randomNumber fun _ _ => rfl).comp h

/-- A coin with the bias `c m / n`: draw `j < n`, and test whether `j / c < m`. -/
theorem ratio {c : ℕ} (hc : 0 < c) (hm : Elementary m) (hn : Elementary n) (pos : ∀ i a, 0 < n i a) :
    Drawable fun i a => coin (c * m i a / n i a) := by
  refine ((upTo (hn.sub (.nat 1))).map (f := fun i a j => decide (j / c < m i a))
    ((Elementary.id.snd.div (.nat c)).lt (hm.comp Elementary.id.fst))).congr fun i a => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pos i a).ne'
  have size : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.2 k.succ_pos
  rw [hk, Law.map_eq_coin, coin_eq_clamp]
  refine congrArg coin (Eq.trans ?_ (Law.pr_congr (unif (Fin (k + 1))) (E := fun j => j.val < c * m i a) fun j => ?_))
  · rw [pr_unif, Fin.card_filter_val_lt, Fintype.card_fin, max_eq_right (by positivity), Nat.cast_min,
      ← min_div_div_right size.le, div_self size.ne', Nat.cast_mul]
  · simp [Nat.div_lt_iff_lt_mul hc, mul_comm]

/-- A coin with a fixed rational bias. -/
theorem rational (c : ℚ) : Drawable fun i (_ : A i) => coin c := by
  obtain negative | nonneg := le_total c 0
  · refine (Elementary.const false).pure.congr fun _ _ => ?_
    rw [coin_eq_clamp, max_eq_left ((min_le_right _ _).trans (by exact_mod_cast negative)), coin_zero]
  · obtain ⟨num, h⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 nonneg)
    exact (ratio one_pos (.nat num) (.nat c.den) fun _ _ => c.den_pos).congr fun _ _ => by simp [Rat.cast_def, h]

end Drawable
end SumOfPermutations
