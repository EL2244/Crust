import Vrf.Transparency.Statement.Net
import Vrf.Transparency.Proof.Circuit
/-! Tools for nets: values, what a net computes, depths, and how these pass to a copy inside another net. -/
noncomputable section
namespace Vrf.Transparency
open Classical
variable {I I' T T' O O' : Type}

namespace Wire
/-- The value, when the inputs carry `x` and the AND gates `v`. -/
def eval (x : I → ZMod 2) (v : T → ZMod 2) : Wire I T → ZMod 2
  | input i => x i | zero => 0 | one => 1 | and τ => v τ | add a b => a.eval x v + b.eval x v
variable (x : I → ZMod 2) (v : T → ZMod 2) (din : I → ℕ) (level : T → ℕ)
@[simp] theorem eval_input (i) : (input i : Wire I T).eval x v = x i := rfl
@[simp] theorem eval_and (τ) : (and τ : Wire I T).eval x v = v τ := rfl
@[simp] theorem eval_zero : (0 : Wire I T).eval x v = 0 := rfl
@[simp] theorem eval_one : (1 : Wire I T).eval x v = 1 := rfl
@[simp] theorem eval_add (a b : Wire I T) : (a + b).eval x v = a.eval x v + b.eval x v := rfl
@[simp] theorem eval_bit (b) : (bit b : Wire I T).eval x v = b := by
  unfold bit; split
  · simp [*]
  · next h => rw [eval_zero]; revert b; decide
@[simp] theorem depth_input (i) : (input i : Wire I T).depth din level = din i := rfl
@[simp] theorem depth_and (τ) : (and τ : Wire I T).depth din level = level τ := rfl
@[simp] theorem depth_zero : (0 : Wire I T).depth din level = 0 := rfl
@[simp] theorem depth_one : (1 : Wire I T).depth din level = 0 := rfl
@[simp] theorem depth_add (a b : Wire I T) : (a + b).depth din level = max (a.depth din level) (b.depth din level) := rfl
@[simp] theorem depth_bit (b) : (bit b : Wire I T).depth din level = 0 := by unfold bit; split <;> rfl
section
variable (y : I' → Wire I T) (ι : T' → T)
@[simp] theorem feed_input (i) : (input i : Wire I' T').feed y ι = y i := rfl
@[simp] theorem feed_and (τ) : (and τ : Wire I' T').feed y ι = and (ι τ) := rfl
@[simp] theorem feed_add (a b : Wire I' T') : (a + b).feed y ι = a.feed y ι + b.feed y ι := rfl
end
theorem eval_feed (y : I' → Wire I T) (ι : T' → T) (w : Wire I' T') :
    (w.feed y ι).eval x v = w.eval (fun i => (y i).eval x v) (v ∘ ι) := by
  induction w <;> simp_all [feed, eval]
theorem depth_feed (y : I' → Wire I T) (ι : T' → T) (w : Wire I' T') :
    (w.feed y ι).depth din level = w.depth (fun i => (y i).depth din level) (level ∘ ι) := by
  induction w <;> simp_all [feed, depth]
theorem depth_mono {din din' : I → ℕ} {level level' : T → ℕ} (h : ∀ i, din i ≤ din' i) (h' : ∀ τ, level τ ≤ level' τ)
    (w : Wire I T) : w.depth din level ≤ w.depth din' level' := by
  induction w <;> simp_all only [depth, le_refl]
  exact max_le_max ‹_› ‹_›
theorem depth_shift {din din' : I → ℕ} {level level' : T → ℕ} {d : ℕ} (h : ∀ i, din i ≤ d + din' i)
    (h' : ∀ τ, level τ ≤ d + level' τ) (w : Wire I T) : w.depth din level ≤ d + w.depth din' level' := by
  induction w <;> simp_all only [depth, zero_le]
  omega
theorem eval_congr {v v' : T → ZMod 2} {d : ℕ} (h : ∀ τ, level τ < d → v τ = v' τ) (w : Wire I T) (hw : w.depth din level < d) :
    w.eval x v = w.eval x v' := by
  induction w <;> simp_all [depth, eval]
theorem eval_sum {A : Type} (y : A → Wire I T) (l : List A) :
    ((l.map y).foldr (· + ·) 0).eval x v = (l.map fun a => (y a).eval x v).sum := by induction l <;> simp_all
theorem depth_sum {A : Type} (y : A → Wire I T) (l : List A) {d : ℕ} (h : ∀ a, (y a).depth din level ≤ d) :
    ((l.map y).foldr (· + ·) 0).depth din level ≤ d := by induction l <;> simp_all
theorem eval_linear {A B : Type} [Fintype A] (f : (A → ZMod 2) →ₗ[ZMod 2] B → ZMod 2) (y : A → Wire I T) (o : B) :
    (linear f y o).eval x v = f (fun a => (y a).eval x v) o := by
  rw [linear, eval_sum, Finset.sum_map_toList, Finset.sum_filter, ← Finset.univ_sum_single (fun a => (y a).eval x v), map_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : Pi.single a ((y a).eval x v) = (y a).eval x v • (Pi.single a 1 : A → ZMod 2) := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, Pi.smul_apply, smul_eq_mul]
  generalize f _ o = c; generalize eval x v _ = b; revert b c; decide
theorem depth_linear {A B : Type} [Fintype A] (f : (A → ZMod 2) →ₗ[ZMod 2] B → ZMod 2) (y : A → Wire I T) (o : B) {d : ℕ}
    (h : ∀ a, (y a).depth din level ≤ d) : (linear f y o).depth din level ≤ d := depth_sum din level y _ h
end Wire

namespace Net
/-- The values `v` meet the equation of each AND gate. -/
def Solves (N : Net I T O) (x : I → ZMod 2) (v : T → ZMod 2) : Prop :=
  ∀ τ, v τ = (N.ops τ).1.eval x v * (N.ops τ).2.eval x v
/-- The outputs are `f` of the inputs. -/
def Computes (N : Net I T O) (f : (I → ZMod 2) → O → ZMod 2) : Prop :=
  ∀ x v, N.Solves x v → ∀ o, (N.out o).eval x v = f x o
theorem Solves.of_place {N : Net I' T' O'} {ι : T' → T} {y : I' → Wire I T} {x v}
    (s : ∀ τ, v (ι τ) = (N.place ι y τ).1.eval x v * (N.place ι y τ).2.eval x v) : N.Solves (fun i => (y i).eval x v) (v ∘ ι) :=
  fun τ => by simpa [place, Wire.eval_feed] using s τ
/-- A copy computes what the original does. -/
theorem Computes.use {N : Net I' T' O'} {f} (h : N.Computes f) {ι : T' → T} {y : I' → Wire I T} {x v}
    (s : ∀ τ, v (ι τ) = (N.place ι y τ).1.eval x v * (N.place ι y τ).2.eval x v) (o : O') :
    (N.use ι y o).eval x v = f (fun i => (y i).eval x v) o := by
  rw [Net.use, Wire.eval_feed]
  exact h _ _ (.of_place s) o
theorem Layered.place {N : Net I' T' O'} {din' level'} (h : N.Layered din' level') {ι : T' → T} {y : I' → Wire I T} {din level}
    (hy : ∀ i, (y i).depth din level ≤ din' i) (hι : ∀ τ, level (ι τ) = level' τ) (τ : T') :
    (N.place ι y τ).1.depth din level < level (ι τ) ∧ (N.place ι y τ).2.depth din level < level (ι τ) := by
  simp only [Net.place, Wire.depth_feed, hι]
  exact ⟨(Wire.depth_mono hy (fun τ => (hι τ).le) _).trans_lt (h τ).1, (Wire.depth_mono hy (fun τ => (hι τ).le) _).trans_lt (h τ).2⟩
theorem depth_use (N : Net I' T' O') {ι : T' → T} {y : I' → Wire I T} {din level} {d : ℕ}
    (hy : ∀ i, (y i).depth din level ≤ d) (hι : ∀ τ, level (ι τ) ≤ d) (o : O') : (N.use ι y o).depth din level ≤ d := by
  rw [Net.use, Wire.depth_feed]
  induction N.out o <;> simp_all [Wire.depth]
theorem Layered.shift {N : Net I T O} {level} (h : N.Layered 0 level) (d : ℕ) : N.Layered (fun _ => d) fun τ => d + level τ :=
  fun τ => ⟨(Wire.depth_shift (din' := 0) (by simp) (fun _ => le_rfl) _).trans_lt (by simpa using (h τ).1),
    (Wire.depth_shift (din' := 0) (by simp) (fun _ => le_rfl) _).trans_lt (by simpa using (h τ).2)⟩
/-- A layered net has at most one solution. -/
theorem Layered.unique {N : Net I T O} {din level} (h : N.Layered din level) {x v v'} (s : N.Solves x v) (s' : N.Solves x v') :
    v = v' := by
  funext τ
  induction e : level τ using Nat.strong_induction_on generalizing τ with
  | _ d ih =>
    have := fun w => Wire.eval_congr x din level (v := v) (v' := v') (d := d) (fun τ h => ih _ h τ rfl) w
    rw [s, s', this _ (e ▸ (h τ).1), this _ (e ▸ (h τ).2)]
/-- The solution of a layered net. -/
def solve (N : Net I T O) (level : T → ℕ) (x : I → ZMod 2) (τ : T) : ZMod 2 :=
  (N.ops τ).1.eval x (fun σ => if _h : level σ < level τ then N.solve level x σ else 0) *
    (N.ops τ).2.eval x fun σ => if _h : level σ < level τ then N.solve level x σ else 0
termination_by level τ
theorem Layered.solves {N : Net I T O} {din level} (h : N.Layered din level) (x) : N.Solves x (N.solve level x) := fun τ => by
  rw [solve]
  exact congrArg₂ (· * ·) (Wire.eval_congr x din level (fun σ g => by exact dif_pos g) _ (h τ).1)
    (Wire.eval_congr x din level (fun σ g => by exact dif_pos g) _ (h τ).2)
/-- It is enough to exhibit a solution. -/
theorem Layered.computes {N : Net I T O} {din level f} (h : N.Layered din level) (sol : (I → ZMod 2) → T → ZMod 2)
    (s : ∀ x, N.Solves x (sol x) ∧ ∀ o, (N.out o).eval x (sol x) = f x o) : N.Computes f :=
  fun x _ hv o => h.unique (s x).1 hv ▸ (s x).2 o

variable {P R J : Type} [Fintype P] [Fintype T] [Fintype O] {N : P → Net (R ⊕ J) T O} {level : T → ℕ}
  (h : ∀ p, (N p).Layered 0 level) (p : P)
theorem val_circuit (key : J → ZMod 2) (row : R → ZMod 2) (n : Used N) : (circuit N level h p).val key row n =
    n.1.eval (Sum.elim row key) fun τ => (circuit N level h p).val key row (root N (.and τ)) := by
  obtain ⟨w, hw⟩ := n
  induction w with
  | input i => cases i <;> rw [Circuit.val_eq] <;> rfl
  | zero => rw [Circuit.val_eq]; rfl
  | one => rw [Circuit.val_eq]; rfl
  | and τ => rfl
  | add a b ha hb =>
    rw [Circuit.val_xor _ _ _ (show _ = Gate.xor [⟨a, (closed N hw).1⟩, ⟨b, (closed N hw).2⟩] from rfl)]
    simp [ha, hb, Wire.eval]
/-- The circuit accepts exactly when the function that the net computes is zero. -/
theorem accepts_of {key : J → ZMod 2} {row : R → ZMod 2} {y : O → ZMod 2}
    (c : ∀ v, (N p).Solves (Sum.elim row key) v → ∀ o, ((N p).out o).eval (Sum.elim row key) v = y o) :
    (circuit N level h p).Accepts key row ↔ y = 0 := by
  have s : (N p).Solves (Sum.elim row key) fun τ => (circuit N level h p).val key row (root N (.and τ)) := fun τ => by
    exact (Circuit.val_and _ _ _ rfl).trans (by rw [val_circuit, val_circuit]; rfl)
  simp only [Circuit.Accepts, show (circuit N level h p).out = Finset.univ.toList.map fun o => root N ((N p).out o) _ from rfl,
    List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, funext_iff]
  refine forall_congr' fun o => ?_
  rw [val_circuit, ← c _ s]; rfl
theorem accepts_iff {f} (c : (N p).Computes f) (key : J → ZMod 2) (row : R → ZMod 2) :
    (circuit N level h p).Accepts key row ↔ f (Sum.elim row key) = 0 := accepts_of h p (c _)
theorem shape {l : List ℕ} (hl : l.getLast? ≠ some 0) (c : ∀ d, (Finset.univ.filter fun τ => level τ = d).card = (0 :: l).getD d 0) :
    (circuit N level h p).Shape l := by
  refine ⟨le_antisymm (Finset.sup_le fun τ _ => ?_) ?_, fun d => by simp [circuit, c]⟩
  · by_contra g
    have := c (level τ)
    rw [List.getD_eq_default _ _ (by simp; omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this (Finset.mem_univ τ) rfl
  · rcases l.eq_nil_or_concat with rfl | ⟨l, a, rfl⟩
    · simp
    obtain ⟨τ, hτ⟩ := Finset.card_ne_zero.1 ((c (l.length + 1)).trans_ne (by simpa using hl))
    exact le_trans (by simp [(Finset.mem_filter.1 hτ).2]) (Finset.le_sup (f := level) (Finset.mem_univ τ))
end Net
theorem Circuit.Shape.messages {R J W : Type} {C : Circuit R J W} {l} (h : C.Shape l) (ν : ℕ) :
    C.messages ν = (l.map fun g => 2 * ν + 2 * Nat.clog 2 g + 3).sum := by
  rw [Circuit.messages, Fin.sum_univ_eq_sum_range (fun d => 2 * ν + 2 * Nat.clog 2 (C.ands (d + 1)).length + 3), h.1,
    ← Fin.sum_univ_eq_sum_range (fun d => 2 * ν + 2 * Nat.clog 2 (C.ands (d + 1)).length + 3), ← Fin.sum_univ_fun_getElem]
  simp [h.2]
theorem Circuit.Shape.total {R J W : Type} {C : Circuit R J W} {l} (h : C.Shape l) : C.total = l.sum := by
  rw [Circuit.total, Fin.sum_univ_eq_sum_range (fun d => (C.ands (d + 1)).length), h.1,
    ← Fin.sum_univ_eq_sum_range (fun d => (C.ands (d + 1)).length), ← Fin.sum_univ_getElem]
  simp [h.2]

end Vrf.Transparency
