import MerklePuzzles.Cost.Stored

/-!
# Parameters and sizes

The types in the reduction depend on the length `N`. The classes here record how large they are, and instance search
does the bookkeeping.
-/

noncomputable section
namespace MerklePuzzles
open Words

variable [Scale] {m k : ℕ → ℕ} {a b : ℝ} {I J X Y : ℕ → Type}

/-! ## Numbers of size `n ^ o(1)` -/

/-- `m ≤ n ^ o(1)`. -/
class Small (m : ℕ → ℕ) : Prop where
  grows : Grows m 0

instance (priority := high) [h : Small m] : Grows m 0 := h.grows

theorem Small.of_le (k : ℕ → ℕ) [h : Small k] (le : ∀ N, m N ≤ k N) : Small m := ⟨h.grows.of_le le⟩

instance (c : ℕ) : Small fun _ => c := ⟨.const c⟩
instance Small.numeral (c : ℕ) : Small fun _ => OfNat.ofNat c := ⟨.const c⟩
instance : Small logScale := ⟨.logScale⟩
instance [Small m] [Small k] : Small fun N => m N + k N := ⟨(Grows.add (a := 0) (b := 0)).mono (by simp)⟩
instance [Small m] [Small k] : Small fun N => m N * k N := ⟨(Grows.mul (a := 0) (b := 0)).mono (by simp)⟩
instance [Small m] : Small fun N => m N - k N := .of_le m fun _ => Nat.sub_le ..
instance [Small m] : Small fun N => m N / k N := .of_le m fun _ => Nat.div_le_self ..
instance [Small m] (c : ℕ) : Small fun N => m N ^ c := ⟨(Grows.pow (a := 0) c).mono (by simp)⟩
instance : Small repetitions := inferInstanceAs (Small fun N => logScale N * logScale N)

/-! ## The number of elements of a type -/

/-- `J` has at most `n ^ (a + o(1))` elements. -/
class Count (J : ℕ → Type) [∀ N, Numbered (J N)] (a : outParam ℝ) : Prop where
  grows : Grows (fun N => count (J N)) a

/-- `J` has `n ^ o(1)` elements. -/
class Few (J : ℕ → Type) [∀ N, Numbered (J N)] : Prop where
  small : Small fun N => count (J N)

attribute [instance] Count.grows Few.small

section
variable [∀ N, Numbered (I N)] [∀ N, Numbered (J N)]

instance (priority := high) [h : Few J] : Count J 0 := ⟨h.small.grows⟩

theorem Count.infer [h : Count J a] (le : a ≤ b := by exponents) : Count J b := ⟨h.grows.mono le⟩

theorem Count.nonneg (J : ℕ → Type) [∀ N, Numbered (J N)] [h : Count J a] : 0 ≤ a := h.grows.nonneg

instance (C : Type) [Numbered C] : Few fun _ => C := ⟨⟨.const _⟩⟩
instance [h : Small m] : Few fun N => Fin (m N) := ⟨h⟩
instance [h : Small m] [∀ N, NeZero (m N)] : Few fun N => ZMod (m N) := ⟨h⟩
instance [Few I] [Few J] : Few fun N => I N × J N := ⟨inferInstanceAs (Small fun N => count (I N) * count (J N))⟩
instance [Few J] : Few fun N => Option (J N) := ⟨inferInstanceAs (Small fun N => count (J N) + 1)⟩
instance (C : Type) [Numbered C] [Few J] : Few fun N => C → J N :=
  ⟨inferInstanceAs (Small fun N => count (J N) ^ count C)⟩

instance [h : Grows m a] : Count (fun N => Fin (m N)) a := ⟨h⟩
instance [h : Grows m a] [∀ N, NeZero (m N)] : Count (fun N => ZMod (m N)) a := ⟨h⟩
instance [i : Count I a] [j : Count J b] : Count (fun N => I N × J N) (a + b) := ⟨Grows.mul (hf := i.1) (hg := j.1)⟩
instance [j : Count J a] : Count (fun N => Option (J N)) a :=
  ⟨(Grows.add (hf := j.1) (hg := .const 1)).mono (max_le le_rfl j.1.nonneg)⟩
instance (c : ℕ) [j : Count J a] : Count (fun N => Fin c → J N) (c * a) := ⟨Grows.pow (hf := j.1) c⟩
instance [∀ N, NeZero (m N)] [h : Grows (fun N => m N ^ k N) a] : Count (fun N => Fin (k N) → ZMod (m N)) a := ⟨h⟩

end

/-! ## Types whose words have `O(log n)` bits -/

/-- Every word of an element of `X` is at most `n ^ O(1)`. -/
class Short (X : ℕ → Type) [∀ N, Stored (X N)] : Prop where
  bound : ∃ B, Poly B ∧ ∀ N (x : X N) i, word x i ≤ B N

theorem Poly.add : Poly m → Poly k → Poly fun N => m N + k N
  | ⟨_, hm⟩, ⟨_, hk⟩ => (Grows.add (hf := hm) (hg := hk)).poly

theorem Poly.mul : Poly m → Poly k → Poly fun N => m N * k N
  | ⟨_, hm⟩, ⟨_, hk⟩ => (Grows.mul (hf := hm) (hg := hk)).poly

theorem Poly.of_le : Poly k → (∀ N, m N ≤ k N) → Poly m
  | ⟨_, hk⟩, le => (hk.of_le le).poly

theorem Poly.infer (m : ℕ → ℕ) [h : Grows m a] : Poly m := h.poly

section
variable [∀ N, Stored (X N)] [∀ N, Stored (Y N)]

theorem Short.single (v : ∀ N, X N → ℕ) (eq : ∀ N x, word x = single (v N x)) (poly : Poly m)
    (le : ∀ N x, v N x ≤ m N) : Short X :=
  ⟨m, poly, fun N x i => by rw [eq, Words.single]; split_ifs <;> simp [le]⟩

instance : Short fun _ => Unit := .single (fun _ _ => 0) (fun _ _ => rfl) (.infer fun _ => 0) fun _ _ => le_rfl
instance : Short fun _ => Bool :=
  .single (fun _ b => b.toNat) (fun _ _ => rfl) (.infer fun _ => 1) fun _ b => b.toNat_le
open Classical in
instance : Short fun _ => Prop :=
  .single (fun _ p => if p then 1 else 0) (fun _ _ => rfl) (.infer fun _ => 1) fun _ p => by split_ifs <;> simp
instance [h : Grows m a] : Short fun N => Fin (m N) := .single (fun _ i => i) (fun _ _ => rfl) h.poly fun _ i => i.2.le
instance [h : Grows m a] [∀ N, NeZero (m N)] : Short fun N => ZMod (m N) :=
  .single (fun _ z => z.val) (fun _ _ => rfl) h.poly fun _ z => (ZMod.val_lt z).le

instance [h : Short X] (p : ∀ N, X N → Prop) : Short fun N => {x // p N x} :=
  let ⟨B, poly, le⟩ := h.bound
  ⟨B, poly, fun N x => le N x.1⟩

instance [hX : Short X] [hY : Short Y] : Short fun N => X N × Y N := by
  obtain ⟨B, poly, le⟩ := hX.bound
  obtain ⟨B', poly', le'⟩ := hY.bound
  refine ⟨_, poly.add poly', fun N p i => ?_⟩
  have := le N p.1 (i / 2)
  have := le' N p.2 (i / 2)
  show ite _ _ _ ≤ _
  split_ifs <;> omega

instance [h : Short X] : Short fun N => Option (X N) := by
  obtain ⟨B, poly, le⟩ := (inferInstance : Short fun N => Bool × X N).bound
  refine ⟨B, poly, fun N o i => ?_⟩
  cases o with
  | none => simp [word, interleave, Words.single]
  | some x => exact le N (true, x) i

instance [∀ N, Numbered (J N)] [h : Short X] : Short fun N => J N → X N :=
  let ⟨B, poly, le⟩ := h.bound
  ⟨B, poly, fun N f i => by rw [word_table]; split_ifs <;> simp [le]⟩

instance [∀ N, Numbered (I N)] [∀ N, Numbered (J N)] [Short X] : Short fun N => Matrix (I N) (J N) (X N) :=
  ⟨(inferInstance : Short fun N => I N → J N → X N).bound⟩

end

/-! ## Parameters -/

variable [Model]

/-- A number of `O(log n)` bits that is computed from `N` at the cost `n ^ o(1)`. -/
class Param (m : ℕ → ℕ) : Prop where
  runs : Runs 0 fun N _ => single (m N)
  poly : Poly m

theorem Param.of_eq (k : ℕ → ℕ) [h : Param k] (eq : ∀ N, k N = m N) : Param m := funext eq ▸ h

instance (c : ℕ) : Param fun _ => c := ⟨Model.const c, .infer _⟩
instance Param.numeral (c : ℕ) : Param fun _ => OfNat.ofNat c := ⟨Model.const c, .infer _⟩
instance : Param fun N => N := ⟨Model.length, Grows.length.poly⟩
instance : Param scale := ⟨Model.scale, Grows.scale.poly⟩
instance : Param logScale := ⟨Model.logScale, .infer _⟩
instance [h : Param m] [h' : Param k] : Param fun N => m N + k N := ⟨h.runs.op .add h'.runs, h.poly.add h'.poly⟩
instance [h : Param m] [h' : Param k] : Param fun N => m N * k N := ⟨h.runs.op .mul h'.runs, h.poly.mul h'.poly⟩
instance [h : Param m] [h' : Param k] : Param fun N => m N - k N :=
  ⟨h.runs.op .sub h'.runs, h.poly.of_le fun _ => Nat.sub_le ..⟩
instance [h : Param m] [h' : Param k] : Param fun N => m N / k N :=
  ⟨h.runs.op .div h'.runs, h.poly.of_le fun _ => Nat.div_le_self ..⟩
instance [Param m] (c : ℕ) : Param fun N => m N ^ c := by
  induction c with
  | zero => exact .of_eq (fun _ => 1) fun _ => rfl
  | succ c ih => exact .of_eq (fun N => m N ^ c * m N) fun _ => rfl
instance : Param repetitions := inferInstanceAs (Param fun N => logScale N * logScale N)

/-! ## The length of a layout -/

/-- An element of `X` occupies at most `n ^ (a + o(1))` words. -/
class Sized (X : ℕ → Type) [∀ N, Stored (X N)] (a : outParam ℝ) : Prop where
  width : ∃ m, Width m a ∧ ∀ N (x : X N) i, m N ≤ i → word x i = 0

variable [∀ N, Stored (X N)] [∀ N, Stored (Y N)]

theorem Sized.mono (h : Sized X a) (le : a ≤ b := by exponents) : Sized X b :=
  let ⟨m, w, zero⟩ := h.width
  ⟨m, w.mono le, zero⟩

theorem Sized.infer [h : Sized X a] (le : a ≤ b := by exponents) : Sized X b := h.mono le

theorem Sized.nonneg (h : Sized X a) : 0 ≤ a := let ⟨_, w, _⟩ := h.width; w.grows.nonneg

theorem Sized.single (v : ∀ N, X N → ℕ) (eq : ∀ N x, word x = single (v N x)) : Sized X 0 :=
  ⟨_, .const 1, fun N x i (le : 1 ≤ i) => by rw [eq]; exact ite_eq_right (by omega)⟩

theorem Sized.prod (hX : Sized X a) (hY : Sized Y a) : Sized (fun N => X N × Y N) a := by
  obtain ⟨m, w, zero⟩ := hX.width
  obtain ⟨m', w', zero'⟩ := hY.width
  refine ⟨_, (w.add w').add (w.add w'), fun N p i le => ?_⟩
  show ite _ _ _ = 0
  rw [zero N _ _ (by omega), zero' N _ _ (by omega), ite_self]

instance : Sized (fun _ => ℕ) 0 := .single (fun _ v => v) fun _ _ => rfl
instance : Sized (fun _ => Unit) 0 := .single (fun _ _ => 0) fun _ _ => rfl
instance : Sized (fun _ => Bool) 0 := .single (fun _ b => b.toNat) fun _ _ => rfl
open Classical in
instance : Sized (fun _ => Prop) 0 := .single (fun _ p => if p then 1 else 0) fun _ _ => rfl
instance : Sized (fun N => Fin (m N)) 0 := .single (fun _ i => i) fun _ _ => rfl
instance : Sized (fun N => ZMod (m N)) 0 := .single (fun _ z => z.val) fun _ _ => rfl

instance [hX : Sized X a] [hY : Sized Y b] : Sized (fun N => X N × Y N) (max a b) :=
  (hX.mono (le_max_left ..)).prod (hY.mono (le_max_right ..))

instance [h : Sized X a] (p : ∀ N, X N → Prop) : Sized (fun N => {x // p N x}) a :=
  let ⟨m, w, zero⟩ := h.width
  ⟨m, w, fun N x => zero N x.1⟩

instance : Sized (fun _ => ℤ) 0 :=
  let ⟨m, w, zero⟩ := (Sized.prod (X := fun _ => ℕ) (Y := fun _ => ℕ) (a := 0) inferInstance inferInstance).width
  ⟨m, w, fun N z => zero N (z.toNat, (-z).toNat)⟩

instance [h : Sized X a] : Sized (fun N => Option (X N)) a := by
  obtain ⟨m, w, zero⟩ := (Sized.prod (X := fun _ => Bool) (.infer h.nonneg) h).width
  refine ⟨m, w, fun N o i le => ?_⟩
  cases o with
  | none => simp [word, interleave, Words.single]
  | some x => exact zero N (true, x) i le

instance Sized.table [∀ N, Numbered (J N)] [p : Param fun N => count (J N)] [j : Count J a] [h : Sized X b] :
    Sized (fun N => J N → X N) (a + b) := by
  obtain ⟨m, w, zero⟩ := h.width
  refine ⟨_, Width.mul ⟨p.runs, j.grows⟩ w, fun N f i le => ?_⟩
  rw [word_table]
  split_ifs with pos
  · exact zero N _ _ ((Nat.le_div_iff_mul_le pos).2 (by rwa [Nat.mul_comm]))
  · rfl

instance [∀ N, Numbered (I N)] [∀ N, Numbered (J N)] [h : Sized (fun N => I N → J N → X N) a] :
    Sized (fun N => Matrix (I N) (J N) (X N)) a := ⟨h.width⟩

end MerklePuzzles
