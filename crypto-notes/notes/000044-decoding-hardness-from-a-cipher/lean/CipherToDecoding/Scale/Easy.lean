import CipherToDecoding.Scale.Sizes
import Shared.Complexity.Circuit.Boolean

/-!
# Maps with circuits of feasible size

Sizes of types are found by type class inference (`Few`, `Short`), and most maps in the reduction are affine once the
coins are fixed, so that `Easy.affine fun _ => by fun_prop` is the usual proof that a map is easy.
-/

namespace CipherToDecoding
open Complexity Filter Matrix

/-! ## Feasible types -/

/-- A non-empty index set at each scale, of feasible size. -/
class Few (I : ℕ → Type) : Prop where
  finite : ∀ s, Finite (I s)
  nonempty : ∀ s, Nonempty (I s)
  bound : Feasible fun s => Nat.card (I s)

namespace Few
variable {I J : ℕ → Type}

theorem card (I : ℕ → Type) [∀ s, Fintype (I s)] [h : Few I] : Feasible fun s => Fintype.card (I s) := by
  simpa only [Nat.card_eq_fintype_card] using h.bound

theorem of_card [∀ s, Fintype (I s)] [ne : ∀ s, Nonempty (I s)] (h : Feasible fun s => Fintype.card (I s)) : Few I :=
  ⟨fun _ => inferInstance, ne, by simpa only [Nat.card_eq_fintype_card] using h⟩

theorem fin {f : ℕ → ℕ} (h : Feasible f) (pos : ∀ s, 0 < f s) : Few fun s => Fin (f s) :=
  have (s : ℕ) : Nonempty (Fin (f s)) := ⟨⟨0, pos s⟩⟩
  of_card (by simpa only [Fintype.card_fin] using h)

instance const {A : Type} [Finite A] [Nonempty A] : Few fun _ => A := ⟨fun _ => ‹_›, fun _ => ‹_›, .const _⟩
instance two_pow : Few fun s => Fin (2 ^ s) := fin .two_pow fun _ => Nat.two_pow_pos _
instance two_pow_mul (c : ℕ) : Few fun s => Fin (2 ^ (c * s)) := fin (.two_pow_mul c) fun _ => Nat.two_pow_pos _

instance prod [hI : Few I] [hJ : Few J] : Few fun s => I s × J s := by
  obtain ⟨_, _, hI⟩ := hI
  obtain ⟨_, _, hJ⟩ := hJ
  exact ⟨fun _ => inferInstance, fun _ => inferInstance, by simpa only [Nat.card_prod] using hI.mul hJ⟩

instance sum [hI : Few I] [hJ : Few J] : Few fun s => I s ⊕ J s := by
  obtain ⟨_, ne, hI⟩ := hI
  obtain ⟨_, _, hJ⟩ := hJ
  exact ⟨fun _ => inferInstance, fun s => (ne s).map .inl, by simpa only [Nat.card_sum] using hI.add hJ⟩

instance option [hI : Few I] : Few fun s => Option (I s) :=
  have (s : ℕ) : Fintype (I s) := have := hI.finite s; Fintype.ofFinite _
  of_card (by simpa only [Fintype.card_option] using (card I).succ)

end Few

/-- A type of bit strings at each scale, of feasible length. -/
class Short (X : ℕ → Type) [∀ s, Bits (X s)] : Prop where
  bound : Feasible fun s => len (X s)

namespace Short
variable {I J X Y : ℕ → Type} [∀ s, Bits (X s)] [∀ s, Bits (Y s)]

instance const {A : Type} [Bits A] : Short fun _ => A := ⟨.const _⟩

instance prod [hX : Short X] [hY : Short Y] : Short fun s => X s × Y s :=
  ⟨by simpa only [len_prod] using hX.bound.add hY.bound⟩

instance pi [∀ s, Finite (I s)] [Few I] [hX : Short X] : Short fun s => I s → X s :=
  have (s : ℕ) : Fintype (I s) := Fintype.ofFinite _
  ⟨by simpa only [len_fun] using (Few.card I).mul hX.bound⟩

instance matrix [∀ s, Finite (I s)] [∀ s, Finite (J s)] [Few I] [Few J] [Short X] :
    Short fun s => Matrix (I s) (J s) (X s) :=
  pi (I := I) (X := fun s => J s → X s)

end Short

macro_rules | `(tactic| feasible) => `(tactic| with_reducible first | exact Few.card _ | exact Short.bound)

/-! ## Easy maps -/

variable {I J K X Y Z : ℕ → Type} [∀ s, Bits (X s)] [∀ s, Bits (Y s)] [∀ s, Bits (Z s)]

/-- `f` has circuits of feasible size. The paper calls such a map efficient. -/
def Easy (f : ∀ s, X s → Y s) : Prop := ∃ S, Feasible S ∧ ∀ᶠ s in atTop, HasCirc (f s) (S s)

namespace Easy

theorem of_circ {f : ∀ s, X s → Y s} {S : ℕ → ℕ} (h : ∀ s, HasCirc (f s) (S s)) (hS : Feasible S) : Easy f :=
  ⟨S, hS, .of_forall h⟩

theorem congr {f g : ∀ s, X s → Y s} (h : Easy f) (e : ∀ s x, g s x = f s x) : Easy g :=
  h.imp fun _ h => ⟨h.1, h.2.mono fun s h => h.congr (e s)⟩

theorem proj {f : ∀ s, X s → Y s} (h : ∀ s, IsProj (f s)) : Easy f := of_circ (fun s => (h s).hasCirc) (.const 0)

theorem affine [Short X] [Short Y] {f : ∀ s, X s → Y s} (h : ∀ s, IsAffine (f s)) : Easy f :=
  of_circ (fun s => (h s).hasCirc) (by feasible)

theorem id : Easy fun s (x : X s) => x := proj fun _ => .id

theorem const (c : ∀ s, Y s) : Easy fun s (_ : X s) => c s := proj fun _ => .const _

theorem comp {g : ∀ s, Y s → Z s} {f : ∀ s, X s → Y s} (hg : Easy g) (hf : Easy f) : Easy fun s x => g s (f s x) :=
  let ⟨_, hS, hg⟩ := hg
  let ⟨_, hT, hf⟩ := hf
  ⟨_, hS.add hT, (hg.and hf).mono fun _ h => h.1.comp h.2⟩

theorem prodMk {f : ∀ s, X s → Y s} {g : ∀ s, X s → Z s} (hf : Easy f) (hg : Easy g) : Easy fun s x => (f s x, g s x) :=
  let ⟨_, hS, hf⟩ := hf
  let ⟨_, hT, hg⟩ := hg
  ⟨_, hS.add hT, (hf.and hg).mono fun _ h => h.1.prodMk h.2⟩

theorem fst {f : ∀ s, X s → Y s × Z s} (h : Easy f) : Easy fun s x => (f s x).1 := (proj fun _ => IsProj.id.fst).comp h

theorem snd {f : ∀ s, X s → Y s × Z s} (h : Easy f) : Easy fun s x => (f s x).2 := (proj fun _ => IsProj.id.snd).comp h

theorem apply [∀ s, Finite (I s)] {f : ∀ s, X s → I s → Y s} (h : Easy f) (i : ∀ s, I s) :
    Easy fun s x => f s x (i s) :=
  (proj (f := fun s (v : I s → Y s) => v (i s)) fun s => IsProj.apply (i s)).comp h

theorem entry [∀ s, Finite (I s)] [∀ s, Finite (J s)] {f : ∀ s, X s → Matrix (I s) (J s) (Y s)} (h : Easy f)
    (i : ∀ s, I s) (j : ∀ s, J s) : Easy fun s x => f s x (i s) (j s) :=
  (apply (Y := fun s => J s → Y s) (f := f) h i).apply j

/-- If a map is easy for every choice of a parameter, then one bound serves for all its values. -/
theorem uniform {A : ℕ → Type} [∀ s, Nonempty (A s)] {f : ∀ s, A s → X s → Y s}
    (h : ∀ a : ∀ s, A s, Easy fun s => f s (a s)) : ∃ S, Feasible S ∧ ∀ᶠ s in atTop, ∀ a, HasCirc (f s a) (S s) := by
  -- at the scale `s`, take a value that is worst for all the bounds `2 ^ (c * s)` with `c < k`
  have worst (s k : ℕ) : ∃ a, ∀ c < k, HasCirc (f s a) (2 ^ (c * s)) → ∀ b, HasCirc (f s b) (2 ^ (c * s)) := by
    induction k with
    | zero => exact ⟨Classical.arbitrary _, fun c hc => (Nat.not_lt_zero c hc).elim⟩
    | succ k ih =>
      by_cases all : ∀ b, HasCirc (f s b) (2 ^ (k * s))
      · refine ih.imp fun a ha c hc => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
        exacts [ha c hc, fun _ => all]
      · obtain ⟨b, hb⟩ := not_forall.1 all
        exact ⟨b, fun c hc small => (hb (small.mono
          (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right s (Nat.le_of_lt_succ hc))))).elim⟩
  choose a worst using fun s => worst s s
  obtain ⟨S, ⟨c, hS⟩, ha⟩ := h a
  refine ⟨_, .two_pow_mul c, ?_⟩
  filter_upwards [hS, ha, eventually_gt_atTop c] with s hS ha hc using worst s c hc (ha.mono hS)

theorem op (op : F2 → F2 → F2) {f g : ∀ s, X s → F2} (hf : Easy f) (hg : Easy g) : Easy fun s x => op (f s x) (g s x) :=
  (of_circ (f := fun _ (p : F2 × F2) => op p.1 p.2) (fun _ => IsProj.id.fst.op op IsProj.id.snd) (.const 1)).comp
    (hf.prodMk hg)

theorem mul {f g : ∀ s, X s → F2} (hf : Easy f) (hg : Easy g) : Easy fun s x => f s x * g s x := hf.op (· * ·) hg

theorem add [∀ s, AddCommGroup (Y s)] [∀ s, LinearBits (Y s)] [Short Y] {f g : ∀ s, X s → Y s} (hf : Easy f)
    (hg : Easy g) : Easy fun s x => f s x + g s x :=
  (affine (f := fun s (p : Y s × Y s) => p.1 + p.2) fun _ => IsAffine.id.fst.add IsAffine.id.snd).comp (hf.prodMk hg)

theorem ite [Short Y] {c : ∀ s, X s → F2} {f g : ∀ s, X s → Y s} (hc : Easy c) (hf : Easy f) (hg : Easy g) :
    Easy fun s x => if c s x = 1 then f s x else g s x := by
  obtain ⟨U, hU, hc⟩ := hc
  obtain ⟨S, hS, hf⟩ := hf
  obtain ⟨T, hT, hg⟩ := hg
  exact ⟨fun s => U s + S s + T s + 3 * len (Y s), by feasible,
    by filter_upwards [hc, hf, hg] with s hc hf hg using hc.ite hf hg⟩

/-- A choice that does not depend on the input. -/
theorem cases (c : ℕ → Prop) [∀ s, Decidable (c s)] {f g : ∀ s, X s → Y s} (hf : Easy f) (hg : Easy g) :
    Easy fun s x => if c s then f s x else g s x :=
  (proj (f := fun s (p : Y s × Y s) => if c s then p.1 else p.2) fun s => .ite (c s) IsProj.id.fst IsProj.id.snd).comp
    (hf.prodMk hg)

variable [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] [∀ s, Fintype (K s)] [hI : Few I] [Few J] [Few K]

theorem pi {f : ∀ s, X s → I s → Y s} (h : ∀ i : ∀ s, I s, Easy fun s x => f s x (i s)) : Easy f :=
  have := hI.nonempty
  let ⟨_, hS, h⟩ := uniform (f := fun s i x => f s x i) h
  ⟨_, (Few.card I).mul hS, h.mono fun _ h => .pi_const h⟩

theorem matrix {f : ∀ s, X s → Matrix (I s) (J s) (Y s)}
    (h : ∀ (i : ∀ s, I s) (j : ∀ s, J s), Easy fun s x => f s x (i s) (j s)) : Easy f :=
  pi (Y := fun s => J s → Y s) (f := f) fun i => pi (h i)

theorem sum [∀ s, AddCommGroup (Y s)] [∀ s, LinearBits (Y s)] [Short Y] {f : ∀ s, X s → I s → Y s}
    (h : ∀ i : ∀ s, I s, Easy fun s x => f s x (i s)) : Easy fun s x => ∑ i, f s x i :=
  (affine (f := fun s (v : I s → Y s) => ∑ i, v i) fun _ => .sum _ fun i => .apply i).comp (pi h)

theorem dotProduct {f g : ∀ s, X s → I s → F2} (hf : Easy f) (hg : Easy g) : Easy fun s x => f s x ⬝ᵥ g s x :=
  sum (f := fun s x i => f s x i * g s x i) fun i => (hf.apply i).mul (hg.apply i)

theorem mulVec {f : ∀ s, X s → Matrix (I s) (J s) F2} {g : ∀ s, X s → J s → F2} (hf : Easy f) (hg : Easy g) :
    Easy fun s x => f s x *ᵥ g s x :=
  pi fun i => sum (f := fun s x j => f s x (i s) j * g s x j) fun j => (hf.entry i j).mul (hg.apply j)

theorem matMul {f : ∀ s, X s → Matrix (I s) (J s) F2} {g : ∀ s, X s → Matrix (J s) (K s) F2} (hf : Easy f)
    (hg : Easy g) : Easy fun s x => f s x * g s x :=
  matrix fun i k => sum (f := fun s x j => f s x (i s) j * g s x j (k s)) fun j => (hf.entry i j).mul (hg.entry j k)

end Easy

end CipherToDecoding
