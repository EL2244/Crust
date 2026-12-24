import Vrf.Symmetric.Rows.Statement.Row
import Vrf.Symmetric.Proof.Plain
import Vrf.Vole.Proof.Val
import Vrf.Math.Tables
/-! # Degrees, and the relation of a circuit -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Vole Polynomial
open Math.Sumcheck (IsPoly)
section Deg
variable {K ι : Type} [Field K] {d d' : ℕ} {φ ψ : (ι → K) → K}
/-- The same along curves given as functions. -/
theorem deg_iff : Deg d φ ↔ ∀ (e : ℕ) (x : K → ι → K), (∀ i, IsPoly e fun t => x t i) → IsPoly (d * e) fun t => φ (x t) := by
  refine ⟨fun h e x hx => ?_, fun h e p hp => h e (fun t i => (p i).eval t) fun i => ⟨p i, hp i, fun _ => rfl⟩⟩
  choose p hp using hx
  obtain ⟨r, a, b⟩ := h e p fun i => (hp i).1
  exact ⟨r, a, fun t => by rw [← b]; exact congrArg φ (funext fun i => (hp i).2 t)⟩
theorem Deg.poly (h : Deg d φ) {e : ℕ} {x : K → ι → K} (hx : ∀ i, IsPoly e fun t => x t i) : IsPoly (d * e) fun t => φ (x t) :=
  deg_iff.1 h e x hx
theorem Deg.mono (h : Deg d φ) (l : d ≤ d') : Deg d' φ := deg_iff.2 fun _ _ hx => (h.poly hx).mono (Nat.mul_le_mul_right _ l)
theorem Deg.const (d : ℕ) (c : K) : Deg d fun _ : ι → K => c := deg_iff.2 fun _ _ _ => .const _ _
theorem Deg.coord (i : ι) : Deg 1 fun x : ι → K => x i := deg_iff.2 fun _ _ hx => (hx i).mono (one_mul _).ge
theorem Deg.add (h : Deg d φ) (h' : Deg d ψ) : Deg d fun x => φ x + ψ x := deg_iff.2 fun _ _ hx => (h.poly hx).add (h'.poly hx)
theorem Deg.mul (h : Deg d φ) (h' : Deg d' ψ) : Deg (d + d') fun x => φ x * ψ x :=
  deg_iff.2 fun _ _ hx => ((h.poly hx).mul (h'.poly hx)).mono (add_mul ..).ge
theorem Deg.smul (c : K) (h : Deg d φ) : Deg d fun x => c * φ x := deg_iff.2 fun _ _ hx => (h.poly hx).smul c
theorem Deg.sum {β : Type} (s : Finset β) {f : β → (ι → K) → K} (h : ∀ b ∈ s, Deg d (f b)) : Deg d fun x => ∑ b ∈ s, f b x :=
  deg_iff.2 fun _ _ hx => .sum s fun b hb => (h b hb).poly hx
theorem Deg.ite (c : Prop) [Decidable c] (h : Deg d φ) (h' : Deg d ψ) : Deg d fun x => if c then φ x else ψ x := by
  split_ifs; exacts [h, h']
theorem Deg.dite (c : Prop) [Decidable c] {f : c → (ι → K) → K} {g : ¬ c → (ι → K) → K} (h : ∀ a, Deg d (f a)) (h' : ∀ a, Deg d (g a)) :
    Deg d fun x => if a : c then f a x else g a x := by
  split_ifs with a; exacts [h a, h' a]
/-- Substitution multiplies degrees. -/
theorem Deg.comp {κ : Type} {g : (κ → K) → ι → K} (h : Deg d φ) (hg : ∀ i, Deg d' fun x => g x i) : Deg (d * d') fun x => φ (g x) :=
  deg_iff.2 fun _ _ hx => (h.poly fun i => (hg i).poly hx).mono (mul_assoc ..).ge
theorem Deg.reindex {κ : Type} (h : Deg d φ) (f : ι → κ) : Deg d fun x : κ → K => φ (x ∘ f) :=
  (h.comp fun i => .coord (f i)).mono (mul_one _).le
theorem Deg.line (h : Deg d φ) : LineDeg d φ := fun w v => (h.poly (isPoly_coord w v)).mono (mul_one _).le
theorem deg_bit (i : ι) : Deg 2 fun x : ι → K => x i * x i + x i := ((Deg.coord i).mul (.coord i)).add ((Deg.coord i).mono one_le_two)
end Deg

variable {G Z K S P : Type} {RG : G → Type} {V : Z → Type} [Field K] [Algebra F2 K] {t d : ℕ}
theorem bit_sq (b : F2) : algebraMap F2 K b * algebraMap F2 K b + algebraMap F2 K b = 0 := by
  rw [← map_mul, ← map_add, show b * b + b = 0 by revert b; decide, map_zero]
theorem two_zero : (2 : K) = 0 := by rw [← map_ofNat (algebraMap F2 K) 2, show (OfNat.ofNat 2 : F2) = 0 by decide, map_zero]
theorem wires_back {A : Type} (w : Fin (128 + t) → A) : wires (w ∘ finSumFinEquiv) = w := funext fun i => by simp [wires]
namespace Circuit
variable (C : Circuit K S (128 + t))
omit [Algebra F2 K] in
theorem flat : Flat C.rel := flat_plain _ _
omit [Algebra F2 K] in
theorem graded (h : C.Graded d) : C.rel.Graded d :=
  graded_plain (fun s => fun | .inl n => ((h.1 s n).reindex _).line | .inr i => (deg_bit i).line) fun s n => ((h.2 s n).reindex _).line
theorem boolean : C.rel.Boolean := fun s m _ x q _ i => by
  have : x (.inl i) * x (.inl i) + x (.inl i) = 0 := q (.inr i)
  linear_combination this - x (.inl i) * two_zero (K := K)
theorem holds (s a w) : C.rel.Holds (s, a) w ↔ C.Meets s (wires w) := (holds_plain _ _ s a w).trans
  ⟨fun h => ⟨fun n => h.1 (.inl n), h.2⟩, fun h => ⟨fun | .inl n => h.1 n | .inr i => bit_sq (w i), h.2⟩⟩
end Circuit

variable (R : Direct RG t) {C : Circuit K R.St (128 + t)} (h : R.Exact C d)
include h
theorem Direct.forces {r : R.St → Bits (Fin 128 ⊕ Fin t) → Prop} (a) (hr : ∀ s w, r s w → C.rel.Holds (s, a) w) :
    (R.frame V).Forces r := fun s w e => h.forces s _ ((C.holds s a w).1 (hr s w e))
theorem Direct.holds {s k} (a) (v : R.Valid s k) : C.rel.Holds (s, a) (R.witness s k ∘ finSumFinEquiv) :=
  (C.holds s a _).2 ((wires_back (R.witness s k)).symm ▸ h.honest s k v)
omit h
theorem Direct.head_eq (s k) : (R.witness s k ∘ finSumFinEquiv) ∘ Sum.inl = R.offset k := funext (R.head s k)
theorem Row.honest {ℓ : ℕ} (R : Row RG ℓ) (o : R.Opens) {W O : Type} (offset : R.Key → O) (wit : R.St → R.Key → W)
    {r : R.St → W → Prop} (Γ : Nizk.System r V P O) (good : R.Key → Prop)
    (hr : ∀ s k, good k → R.Valid s k → r s (wit s k) ∧ Γ.secret (wit s k) = offset k) : (R.frame V offset wit).Honest Γ good := fun g => by
  refine ⟨fun y hy => ?_, fun s k hk ho hy _ => hr s k hk ⟨ho, hy⟩⟩
  exact (val_via g _ _).symm ▸ o (fun c => g (.inl c)) y (Math.fixed_left g R.keygen ▸ hy)
/-- What the frame needs, for each proof of the slim shape. With hashed trees the offset must not be zero. -/
theorem Direct.framed {Z : Type} (V : Z → Type) (Ga : Gadget) (Com : Type) [Fintype Com] [Inhabited Com] (dm ln : ℕ) (R : Direct RG t)
    (C : Circuit Ga.K R.St (128 + t)) (h : R.Exact C d) (o : R.Opens) (a) :
    let U := Outer.fixed (S := Ga.lean (Fin 128) (Fin t) Empty Com dm ln) C.rel a
    (R.frame V).Forces U.rel ∧ (R.frame V).Forces U.hiding.rel ∧ ∀ (O : Ops _ Z V) M once n,
      (R.frame V).Honest (O.system M U once n) (fun _ => True) ∧ (R.frame V).Honest (O.system M U.hiding once n) (R.offset · ≠ 0) :=
  ⟨R.forces h a fun _ _ e => e, R.forces h a fun _ _ e => e.1, fun _ _ _ _ =>
    ⟨R.toRow.honest o _ _ _ _ fun s k _ v => ⟨R.holds h a v, R.head_eq s k⟩,
      R.toRow.honest o _ _ _ _ fun s k hk v => ⟨⟨R.holds h a v, fun y hy _ => by
        obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
        exact fun z => hk ((R.head_eq s k).symm.trans z)⟩, R.head_eq s k⟩⟩⟩
end Vrf.Symmetric.Rows
