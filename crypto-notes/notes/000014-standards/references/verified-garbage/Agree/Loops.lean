import Standards.Pseudocode.Lemmas

/-! Their loops against ours. Where their algorithm takes a bound on a loop that the text does not bound, `Limit` says
how it meets ours. -/
namespace Agree
open Standards

theorem range_eq (n : Nat) : List.range n = (List.finRange n).map Fin.val := List.ext_getElem (by simp) (by simp)

theorem range'_eq (a n s : Nat) (e) (he : ∀ i, a + s * i < e ↔ i < n) {μ I h} :
    List.range' a n s = loop a (· < e) (· + s) μ I h := by
  induction n generalizing a with
  | zero => rw [loop, dif_no (by simpa using he 0)]; rfl
  | succ n ih =>
    rw [loop, dif_yes (by simpa using he 0), List.range'_succ, ih _ fun i => by have := he (i + 1); grind]

theorem mapM_range {α : Type} (f : Nat → Option α) (n) (r : List α) :
    (List.range n).mapM f = some r ↔ r.length = n ∧ ∀ i (h : i < r.length), f i = some r[i] := by
  have (l : List Nat) : l.mapM f = some r ↔ l.map f = r.map some := by
    induction l generalizing r <;> cases r <;> simp_all [Option.bind_eq_some_iff] <;> grind
  rw [this, List.ext_getElem_iff]; simp; grind

/-- Bounds on one loop or on several. -/
class Bound (ι : Type) where
  /-- The least of the bounds. -/
  least : ι → Nat
  large (t : Nat) : ∃ b, least b ≥ t

instance : Bound Nat := ⟨id, fun t => ⟨t, Nat.le_refl t⟩⟩

variable {ι : Type} [Bound ι]

/-- Finitely many properties that hold for all large enough bounds hold together. -/
theorem Bound.forall_lt {p : Nat → ι → Prop} (n : Nat) (h : ∀ j < n, ∃ t, ∀ b, least b ≥ t → p j b) :
    ∃ t, ∀ b, least b ≥ t → ∀ j < n, p j b := by
  induction n with
  | zero => exact ⟨0, nofun⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih fun j _ => h j (by omega)
    obtain ⟨u, hu⟩ := h n (by omega)
    exact ⟨t + u, fun b _ => Nat.forall_lt_succ_right.2 ⟨ht b (by omega), hu b (by omega)⟩⟩

/-- The results of `f b`, whose loops stop at the bounds `b`, converge to `x`: each result is `x`, and if `x` is
a result, then all large enough bounds give it. -/
def Limit {α : Type} (f : ι → Option α) (x : Option α) : Prop :=
  (∀ b y, f b = some y → x = some y) ∧ ∀ y, x = some y → ∃ t, ∀ b, Bound.least b ≥ t → f b = some y

theorem Limit.iff {α} {f : ι → Option α} {x} (h : Limit f x) (y) : x = some y ↔ ∃ b, f b = some y :=
  ⟨fun e => let ⟨t, ht⟩ := h.2 y e; (Bound.large t).imp ht, fun ⟨b, e⟩ => h.1 b y e⟩

theorem Limit.bind {α β} {f : ι → Option α} {x} {g : ι → α → Option β} {z} (h : Limit f x)
    (hg : ∀ a, x = some a → Limit (g · a) (z a)) : Limit (fun b => (f b).bind (g b)) (x.bind z) := by
  refine ⟨fun b y e => ?_, fun y e => ?_⟩ <;> obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 e
  · rw [h.1 b a ha]; exact (hg a (h.1 b a ha)).1 b y e
  · obtain ⟨t₁, h₁⟩ := h.2 a ha
    obtain ⟨t₂, h₂⟩ := (hg a ha).2 y e
    exact ⟨t₁ + t₂, fun b _ => Option.bind_eq_some_iff.2 ⟨a, h₁ b (by omega), h₂ b (by omega)⟩⟩

theorem Limit.const {α} (x : Option α) : Limit (fun _ : ι => x) x := ⟨fun _ _ => id, fun _ e => ⟨0, fun _ _ => e⟩⟩

theorem Limit.of_eq {α} {f : ι → Option α} {x} (h : ∀ b, f b = x) : Limit f x := funext h ▸ .const x

/-- A bounded part whose result, which the two sides represent differently, is then used. -/
theorem Limit.bind_map {α α' β} {f : ι → Option α} {x : Option α'} {φ : α' → α} {g : ι → α → Option β} {z}
    (h : Limit f (x.map φ)) (hg : ∀ a, Limit (g · (φ a)) (z a)) : Limit (fun b => (f b).bind (g b)) (x.bind z) := by
  cases x with
  | none => exact h.bind (z := fun _ => none) nofun
  | some a => exact h.bind (z := fun _ => z a) fun _ e => Option.some.inj e ▸ hg a

theorem Limit.map {α α' β} {f : ι → Option α} {x : Option α'} {φ : α' → α} {g : α → β} {z : α' → β}
    (h : Limit f (x.map φ)) (e : ∀ a, g (φ a) = z a) : Limit (fun b => (f b).map g) (x.map z) := by
  have := h.bind (g := fun _ a => some (g a)) fun a _ => .const _
  simpa [Option.map_eq_bind, Function.comp_def, Option.bind_assoc, e] using this

theorem Limit.mapM {α κ} {f : ι → κ → Option α} {x : κ → Option α} (h : ∀ i, Limit (f · i) (x i)) (l : List κ) :
    Limit (fun b => l.mapM (f b)) (l.mapM x) := by
  induction l with
  | nil => exact .const _
  | cons i l ih => simp only [List.mapM_cons]; exact (h i).bind fun a _ => ih.bind fun _ _ => .const _

/-- One bound among several. -/
theorem Limit.part {α} {f : Nat → Option α} {x} (h : Limit f x) (g : ι → Nat)
    (hg : ∀ b, Bound.least b ≤ g b := by simp only [Bound.least]; omega) : Limit (fun b => f (g b)) x :=
  ⟨fun b => h.1 (g b), fun y e => (h.2 y e).imp fun _ ht b hb => ht _ (Nat.le_trans hb (hg b))⟩

end Agree
