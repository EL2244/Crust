import EKEM.Machine.Computes
import EKEM.Machine.Oracles
import EKEM.Straight.Strings

/-! # Strings, derived hash functions and tables in a computation -/

noncomputable section
namespace EKEM
open Complexity

variable {X α β ι : Type} [Bits α] [Bits β] {Γ : Access X} {S S' : Set (X → F2)} {f g : X → List Bool} {a b s t : ℕ}

/-- A computation of `t` steps writes the string `f`, which has `length` bits. -/
def Writes (Γ : Access X) (S : Set (X → F2)) (f : X → List Bool) (length t : ℕ) : Prop :=
  ∃ v : X → Fin length → Bool, Computes Γ S v t ∧ ∀ x, List.ofFn (v x) = f x

/-- Another value with the same bits. -/
theorem Computes.same {u : X → α} {v : X → β} (h : Computes Γ S u t) (sub : wires v ⊆ wires u) : Computes Γ S v t :=
  h.bind (t := 0) (.stored (sub.trans Set.subset_union_right))

theorem Computes.ofFn {v : X → Fin a → Bool} (h : Computes Γ S v t) : Writes Γ S (fun x => .ofFn (v x)) a t :=
  ⟨v, h, fun _ => rfl⟩

theorem Computes.first {v : X → ℕ → Bool} (h : Computes Γ S (fun x (i : Fin a) => v x i) t) :
    Writes Γ S (fun x => first a (v x)) a t :=
  ⟨_, h, fun _ => first_eq_ofFn.symm⟩

theorem Computes.string {u : X → α} {g : α → List Bool} (hu : Computes Γ S u s) (hg : StraightString g a t)
    (mode : Γ.mode = .classical := by first | assumption | rfl) : Writes Γ S (fun x => g (u x)) a (s + t) :=
  let ⟨_, hv, eq⟩ := hg
  ⟨_, hu.straight hv, fun _ => eq _⟩

namespace Writes

theorem length (h : Writes Γ S f a t) (x : X) : (f x).length = a := by
  obtain ⟨v, -, eq⟩ := h
  rw [← eq, List.length_ofFn]

theorem cast (h : Writes Γ S f a s) (eq : a = b) (le : s ≤ t) : Writes Γ S f b t :=
  eq ▸ h.imp fun _ h => ⟨h.1.mono le, h.2⟩

theorem congr (h : Writes Γ S f a t) (eq : ∀ x, f x = g x) : Writes Γ S g a t := funext eq ▸ h

theorem weaken (h : Writes Γ S f a t) (sub : S ⊆ S') : Writes Γ S' f a t := h.imp fun _ h => ⟨h.1.weaken sub, h.2⟩

theorem share {v : X → β} (h : Writes Γ S f a s) (hv : ∀ S', S ⊆ S' → Writes Γ S' f a 0 → Computes Γ S' v t) :
    Computes Γ S v (s + t) :=
  let ⟨u, hu, eq⟩ := h
  hu.share fun S' sub hu => hv S' sub ⟨u, hu, eq⟩

theorem const (x : List Bool) : Writes Γ S (fun _ => x) x.length 0 :=
  ⟨fun _ => x.get, .const _, fun _ => List.ofFn_get x⟩

/-- The bits of the string at any fixed places. -/
theorem read [Finite ι] (h : Writes Γ S f a t) (place : ι → ℕ) :
    Computes Γ S (fun x i => padded (f x) (place i)) t := by
  obtain ⟨v, hv, eq⟩ := h
  exact (hv.free (fun v i => padded (.ofFn v) (place i)) (.pi fun _ => isProj_padded_ofFn .id _)).congr
    fun x => by rw [eq]

theorem bits (h : Writes Γ S f a t) (b : ℕ) : Computes Γ S (fun x (i : Fin b) => padded (f x) i) t := h.read _

theorem first (h : Writes Γ S f a t) (b : ℕ) (place : ℕ → ℕ := id) :
    Writes Γ S (fun x => first b fun i => padded (f x) (place i)) b t :=
  (h.read fun i : Fin b => place i).first

theorem take (h : Writes Γ S f a t) (b : ℕ) : Writes Γ S (fun x => (f x).take b) (min b a) t :=
  (h.first (min b a)).congr fun x => take_first.symm.trans (congrArg _ (first_padded (h.length x)))

theorem drop (h : Writes Γ S f a t) (b : ℕ) : Writes Γ S (fun x => (f x).drop b) (a - b) t :=
  (h.first (a - b) (b + ·)).congr fun x => drop_first.symm.trans (congrArg _ (first_padded (h.length x)))

theorem append (hf : Writes Γ S f a s) (hg : Writes Γ S g b t) : Writes Γ S (fun x => f x ++ g x) (a + b) (s + t) := by
  obtain ⟨v, hv, eq⟩ := hf
  obtain ⟨v', hv', eq'⟩ := hg
  exact ⟨_, (hv.pair hv').free fun p => Fin.append p.1 p.2, fun x => by rw [List.ofFn_fin_append, eq, eq']⟩

theorem flatMap {f : X → ι → List Bool} (l : List ι) (h : ∀ i, Writes Γ S (f · i) a t) :
    Writes Γ S (fun x => l.flatMap (f x)) (l.length * a) (l.length * t) := by
  induction l with
  | nil => exact (const []).cast (by simp) (by simp)
  | cons i l ih => exact ((h i).append ih).cast (by simp [add_mul, add_comm]) (by simp [add_mul, add_comm])

theorem eq (hf : Writes Γ S f a s) (hg : Writes Γ S g b t) :
    Computes Γ S (fun x => decide (f x = g x)) (s + t + 10 * b) := by
  obtain rfl | ne := eq_or_ne a b
  · obtain ⟨v, hv, eq⟩ := hf
    obtain ⟨v', hv', eq'⟩ := hg
    exact (((hv.pair hv').circuit (.decideEq (IsProj.id.fst.hasCirc (s := 0)) (IsProj.id.snd.hasCirc (s := 0)))).congr
      fun x => by simp only [← eq, ← eq', List.ofFn_inj]).mono (by simp; omega)
  · refine ((Computes.const false).congr fun x => (decide_eq_false fun h => ne ?_).symm).mono (Nat.zero_le _)
    rw [← hf.length x, h, hg.length]

theorem xor (hf : Writes Γ S f a s) (hg : Writes Γ S g b t) (k : ℕ) :
    Writes Γ S (fun x => EKEM.first k fun i => padded (f x) i ^^ padded (g x) i) k (s + t + 5 * k) :=
  Computes.first <| (((hf.bits k).pair (hg.bits k)).circuit (g := fun p i => p.1 i ^^ p.2 i) (.pi_const fun i =>
    .boolOp _ (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop)))).mono (by simp)

end Writes

theorem Computes.and {p q : X → Bool} (hp : Computes Γ S p s) (hq : Computes Γ S q t) :
    Computes Γ S (fun x => p x && q x) (s + t + 5) :=
  (hp.pair hq).circuit (.boolOp Bool.and (IsProj.id.fst.hasCirc (s := 0)) (IsProj.id.snd.hasCirc (s := 0)))

theorem Computes.cond {p : X → Bool} {v v' : X → β} {u : ℕ} (hp : Computes Γ S p s) (hv : Computes Γ S v t)
    (hv' : Computes Γ S v' u) : Computes Γ S (fun x => if p x then v x else v' x) (s + (t + u) + 15 * len β) :=
  ((hp.pair (hv.pair hv')).circuit (g := fun r => if r.1 then r.2.1 else r.2.2)
    (.ifThenElse (by simpa using IsProj.id.fst.hasCirc (s := 0)) (IsProj.id.snd.fst.hasCirc (s := 0))
      (IsProj.id.snd.snd.hasCirc (s := 0)) (u := 0))).mono (by omega)

/-! ## Hash functions -/

/-- The hash function `O` can be evaluated at `k` steps for each bit of the question and the answer, and `k₀` more. -/
def Asks (Γ : Access X) (S : Set (X → F2)) (O : X → Hash) (k : ℕ := 2200) (k₀ : ℕ := 2 ^ 25) : Prop :=
  ∀ S', S ⊆ S' → ∀ q, ∀ a ≤ 2 ^ 30, ∀ b ≤ 2 ^ 30, Writes Γ S' q a 0 →
    Computes Γ S' (fun x (j : Fin b) => O x (q x) j) (k * (a + b) + k₀)

namespace Asks
variable {O : X → Hash} {k k₀ k' k₀' : ℕ}

theorem mono (h : Asks Γ S O k k₀) (le : k ≤ k' := by norm_num) (le₀ : k₀ ≤ k₀' := by norm_num) : Asks Γ S O k' k₀' :=
  fun S' sub q a ha b hb hq => (h S' sub q a ha b hb hq).mono (by gcongr)

theorem weaken (h : Asks Γ S O k k₀) (sub : S ⊆ S') : Asks Γ S' O k k₀ := fun _ sub' => h _ (sub.trans sub')

theorem first (h : Asks Γ S O k k₀) (hq : Writes Γ S f a t) (b : ℕ) (ha : a ≤ 2 ^ 30 := by omega)
    (hb : b ≤ 2 ^ 30 := by omega) : Writes Γ S (fun x => first b (O x (f x))) b (t + (k * (a + b) + k₀)) :=
  (hq.share fun S' sub => h S' sub f a ha b hb).first

theorem prefixed (name : List Bool) (short : name.length ≤ 1024) :
    Asks Γ S (fun x q => Γ.hash x (name ++ q)) 1000 (2 ^ 21) := by
  intro S' _ q a ha b hb hq
  obtain ⟨v, hv, eq⟩ := (Writes.const name).append hq
  refine ((hv.bind (.query b (by rw [maxQuery_def]; omega) (by rw [maxQuery_def]; omega) Set.subset_union_right)).congr
    fun x => by rw [eq]).mono ?_
  simp only [hashCost, solverSteps]
  omega

theorem self : Asks Γ S Γ.hash := (prefixed [] (by simp)).mono

theorem under (name : List Bool) (short : name.length ≤ 1024) :
    Asks Γ S (fun x => under name (Γ.hash x)) 1000 (2 ^ 21) :=
  fun S' sub q a ha b hb hq => (prefixed name short S' sub q a ha b hb hq).congr fun x => funext fun j =>
    (ite_eq_left (by rw [maxQuery_def, hq.length]; omega)).symm

end Asks

/-! ## Tables -/

/-- A table of `m` entries, with `2 ^ k` bits for each. -/
def tableOf {m : ℕ} (k : ℕ) (v : Fin m → β) (i : Fin (m * 2 ^ k)) : Bool :=
  if h : i % 2 ^ k < len β then
    F2.toBool (bit ((Fintype.equivFinOfCardEq card_idx).symm ⟨_, h⟩)
      (v ⟨i / 2 ^ k, Nat.div_lt_of_lt_mul (i.2.trans_eq (Nat.mul_comm ..))⟩))
  else false

@[fun_prop] theorem isProj_tableOf {m : ℕ} (k : ℕ) {v : α → Fin m → β} (h : IsProj v) :
  IsProj fun x => tableOf k (v x) := by
  refine .pi fun i => ?_
  unfold tableOf
  split_ifs
  exacts [(((IsProj.apply _).comp h).bit _).toBool, .const _]

theorem Computes.lookup {m k : ℕ} {v : X → Fin m → β} {i : X → Fin m} (mode : Γ.mode = .classical)
    (table : (fun x => padded (.ofFn (tableOf k (v x)))) ∈ Γ.tables) (room : len β ≤ 2 ^ k) (hf : Writes Γ S f a 0)
    (index : ∀ x, number (f x) = i x) (short : k + a ≤ 1024 := by omega) :
    Computes Γ S (fun x => v x (i x)) (2 ^ k * (k + a + 1)) := by
  have one (j : Idx β) : Computes Γ S (fun x => bit j (v x (i x))) (k + a + 1) := by
    let l : Fin (len β) := Fintype.equivFinOfCardEq card_idx j
    have lt := l.2.trans_le room
    obtain ⟨q, hq, eq⟩ := (Writes.const (binary k l)).append hf
    refine (((hq.bind (.entry mode (by simpa using short) table Set.subset_union_right)).free F2.ofBool).congr
      fun x => ?_).mono (by simp)
    have inside : l.val + 2 ^ k * (i x).val < m * 2 ^ k := by nlinarith [(i x).2]
    rw [eq, number_append, number_binary lt, index, length_binary, padded_ofFn, dite_eq_left inside]
    simp [tableOf, Nat.mod_eq_of_lt lt, Nat.add_mul_div_left, Nat.div_eq_of_lt lt]
    simp [l]
  exact ((pi (v := fun x j => bit j (v x (i x))) one).bind (t := 0) (.stored (wires_subset.2 fun j =>
    .inr ⟨⟨j, ()⟩, rfl⟩))).mono (Nat.mul_le_mul_right _ (card_idx.trans_le room))

end EKEM
