import Shared.Quantum.Programs.Runs

/-! # Reversible classical computation, gate by gate

`Recodes c x y` says that one circuit of `c` gates turns the bit string `x p` into the bit string `y p`, for every `p`. The
relation is symmetric, which is all that Bennett's method of computing and uncomputing needs. -/

noncomputable section
namespace Shared.Quantum
open Matrix Function Complexity
variable [Model] {I κ μ ν σ α β : Type} {c c' : ℝ}

/-- One circuit of cost `c` turns each string `x p` into `y p`, and restores its ancillas. -/
def Recodes (c : ℝ) (x : I → κ → Bool) (y : I → μ → Bool) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (U : Op (ι → Bool)) (u : κ ↪ ι) (v : μ ↪ ι),
    (Exactly c fun _ => U) ∧ ∀ p, U *ᵥ ket (pad u (x p)) = ket (pad v (y p))

namespace Recodes
variable {x : I → κ → Bool} {y : I → μ → Bool} {z : I → ν → Bool}

theorem mono : Recodes c x y → c ≤ c' → Recodes c' x y
  | ⟨ι, _, _, U, u, v, h, e⟩, hc => ⟨ι, _, _, U, u, v, h.mono hc, e⟩

/-- Bits may be renamed, and zeros added, at no cost. -/
theorem padding [Finite μ] (w : κ ↪ μ) (h : ∀ p k, y p (w k) = x p k) (h' : ∀ p, ∀ i ∉ Set.range w, y p i = false) :
    Recodes 0 x y :=
  letI := Fintype.ofFinite μ
  letI := Classical.decEq μ
  ⟨μ, _, _, 1, w, .refl μ, .one, fun p => by rw [one_mulVec, pad_refl, pad_eq (h p) (h' p)]⟩

theorem rename [Finite μ] (w : κ ≃ μ) (h : ∀ p k, y p (w k) = x p k) : Recodes 0 x y :=
  padding w.toEmbedding h fun _ i hi => (hi (w.surjective i)).elim

theorem zeros [Finite κ] (x : I → κ → Bool) (ν : Type) [Finite ν] : Recodes 0 x fun p => Sum.elim (x p) fun _ : ν => false :=
  padding .inl (fun _ _ => rfl) fun | _, .inl k, h => (h ⟨k, rfl⟩).elim | _, .inr _, _ => rfl

theorem symm : Recodes c x y → Recodes c y x
  | ⟨ι, _, _, U, u, v, h, e⟩ => ⟨ι, _, _, Uᴴ, v, u, h.inverse, fun p => by
    rw [← e, mulVec_mulVec, IsIsometry.conjTranspose_mul (h.isUnitary (Classical.arbitrary _)), one_mulVec]⟩

theorem trans : Recodes c x y → Recodes c' y z → Recodes (c + c') x z
  | ⟨ι, _, _, U, u, v, h, e⟩, ⟨ι', _, _, U', v', w, h', e'⟩ => by
    obtain ⟨g, hg⟩ := exists_glue v v'
    have idle {τ : Type} [Fintype τ] [DecidableEq τ] (w : τ ↪ ι ⊕ ι') {U : Op (τ → Bool)} {a b : τ → Bool}
        (e : U *ᵥ ket a = ket b) : onWires w U *ᵥ ket (pad w a) = ket (pad w b) := by
      rw [← basisMap_mulVec_ket, mulVec_mulVec, onWires_mul_pad, ← mulVec_mulVec, e, basisMap_mulVec_ket]
    refine ⟨ι ⊕ ι', _, _, _, u.trans .inl, w.trans g, (h.embed .inl).andThen (h'.embed g), fun p => ?_⟩
    rw [← mulVec_mulVec, pad_trans, idle _ (e p), ← pad_trans, ← hg, pad_trans, idle _ (e' p), pad_trans]

theorem frame [Finite ν] (t : I → ν → Bool) :
    Recodes c x y → Recodes c (fun p => Sum.elim (x p) (t p)) fun p => Sum.elim (y p) (t p)
  | ⟨ι, _, _, _, u, v, h, e⟩ =>
    letI := Fintype.ofFinite ν
    letI := Classical.decEq ν
    ⟨ι ⊕ ν, _, _, _, u.sumMap (.refl ν), v.sumMap (.refl ν), h.embed .inl, fun p => by
      rw [pad_sumMap, pad_sumMap, ← sideBySide_ket, onWires_inl_sideBySide, e, sideBySide_ket]⟩

/-- **One gate** applies any permutation `π` to three distinct bits. -/
theorem gate [Finite κ] {y : I → κ → Bool} {i j k : κ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (π : Bool × Bool × Bool → Bool × Bool × Bool) (hπ : Injective π)
    (changed : ∀ p, (y p i, y p j, y p k) = π (x p i, x p j, x p k))
    (kept : ∀ p l, l ≠ i → l ≠ j → l ≠ k → y p l = x p l) : Recodes 1 x y := by
  let := Fintype.ofFinite κ
  let := Classical.decEq κ
  let w : Fin 3 ↪ κ := ⟨![i, j, k], fun a b => by fin_cases a <;> fin_cases b <;> simp [*, hij.symm, hik.symm, hjk.symm]⟩
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    ⟨fun v => (v 0, v 1, v 2), fun t => ![t.1, t.2.1, t.2.2], fun v => funext fun a => by fin_cases a <;> rfl, fun _ => rfl⟩
  let ρ := e.trans ((Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπ)).trans e.symm)
  refine ⟨κ, _, _, onWires w (basisMap ρ), .refl κ, .refl κ, Exactly.gate (Model.perm ρ) w, fun p => ?_⟩
  rw [pad_refl, pad_refl, onWires_basisMap, basisMap_mulVec_ket]
  have : e (y p ∘ w) = π (e (x p ∘ w)) := changed p
  exact congrArg ket ((eq_overwrite_iff w (ρ (x p ∘ w)) (y p) (x p)).2 ⟨fun l hl => kept p l (fun h => hl ⟨0, h.symm⟩)
    (fun h => hl ⟨1, h.symm⟩) fun h => hl ⟨2, h.symm⟩, e.eq_symm_apply.2 this⟩).symm

/-- A loop, where `x s` is the string after the steps in `s`. -/
theorem loop [Finite κ] [Fintype σ] [DecidableEq σ] (x : Finset σ → I → κ → Bool)
    (h : ∀ s, ∀ a ∉ s, Recodes c (x s) (x (insert a s))) : Recodes (Fintype.card σ * c) (x ∅) (x Finset.univ) := by
  rw [← Finset.card_univ]
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => exact (rename (.refl κ) fun _ _ => rfl).mono (by simp)
  | insert a s ha ih => exact (ih.trans (h s a ha)).mono (by simp [ha, add_mul])

/-- Adds to each bit of `t` a function of two bits of `y`, with one gate each. -/
theorem xorInto [Finite μ] [Nontrivial μ] [Fintype ν] (y : I → μ → Bool) (t f : I → ν → Bool)
    (hf : ∀ k, ∃ (i j : μ) (op : Bool → Bool → Bool), ∀ p, f p k = op (y p i) (y p j)) :
    Recodes (Fintype.card ν) (fun p => Sum.elim (y p) (t p)) fun p => Sum.elim (y p) fun k => t p k ^^ f p k := by
  classical
  have := loop (c := 1) (fun s p => Sum.elim (y p) fun k => if k ∈ s then t p k ^^ f p k else t p k) fun s k hk => by
    obtain ⟨i, j, op, hij, e⟩ : ∃ (i j : μ) (op : Bool → Bool → Bool), i ≠ j ∧ ∀ p, f p k = op (y p i) (y p j) := by
      obtain ⟨i, j, op, e⟩ := hf k
      rcases eq_or_ne i j with rfl | hij
      · obtain ⟨j, hj⟩ := exists_ne i
        exact ⟨i, j, fun a _ => op a a, hj.symm, e⟩
      · exact ⟨i, j, op, hij, e⟩
    refine gate (i := .inl i) (j := .inl j) (k := .inr k) (by simpa) (by simp) (by simp)
      (fun b => (b.1, b.2.1, b.2.2 ^^ op b.1 b.2.1)) (Involutive.injective fun _ => by simp) (by simp [hk, e]) ?_
    rintro p (l | l) <;> simp +contextual
  simpa using this

/-- Runs a Boolean circuit and keeps all its wires. -/
theorem wires [Bits α] {n : ℕ} {S : Set (α → F2)} (h : AddGates (inputs α) n S) :
    ∃ (μ : Type) (_ : Finite μ) (_ : Nontrivial μ) (y : α → μ → Bool), Recodes n qubits y ∧
      ∀ f ∈ S, ∃ (i : μ) (u : Bool → F2), ∀ a, f a = u (y a i) := by
  induction h with
  | start =>
    refine ⟨Idx α ⊕ Bool, inferInstance, Sum.inr_injective.nontrivial, _, (zeros qubits Bool).mono (by simp), ?_⟩
    rintro f (⟨j, rfl⟩ | ⟨b, rfl⟩)
    exacts [⟨.inl j, F2.ofBool, fun _ => (F2.ofBool_toBool _).symm⟩, ⟨.inr true, fun _ => b, fun _ => rfl⟩]
  | @gate n S f g op _ hf hg ih =>
    obtain ⟨μ, _, _, y, h, hS⟩ := ih
    obtain ⟨i, u, hu⟩ := hS f hf
    obtain ⟨j, v, hv⟩ := hS g hg
    have new := xorInto y (fun _ _ => false) (fun a (_ : Unit) => F2.toBool (op (f a) (g a)))
      fun _ => ⟨i, j, fun a b => F2.toBool (op (u a) (v b)), by simp [hu, hv]⟩
    refine ⟨μ ⊕ Unit, inferInstance, Sum.inl_injective.nontrivial, _, ((h.trans (zeros y Unit)).trans new).mono (by simp), ?_⟩
    rintro f (rfl | hf)
    · exact ⟨.inr (), F2.ofBool, by simp⟩
    · obtain ⟨i, u, hu⟩ := hS f hf
      exact ⟨.inl i, u, hu⟩

/-- **Bennett's method:** compute, copy the bits `T` of the result, and uncompute. -/
theorem append [Bits α] [Bits β] [Fintype ν] {f : α → β} {s : ℕ} (h : HasCirc f s) (T : ν → Idx β) :
    Recodes (2 * s + Fintype.card ν) qubits fun a => Sum.elim (qubits a) fun k => qubits (f a) (T k) := by
  obtain ⟨n, hn, S, hS, out⟩ := h
  obtain ⟨μ, _, _, y, h, hy⟩ := wires hS
  have copy := xorInto y (fun _ _ => false) (fun a k => qubits (f a) (T k)) fun k =>
    have ⟨i, u, e⟩ := hy _ (out (T k))
    ⟨i, i, fun b _ => F2.toBool (u b), fun a => congrArg F2.toBool (e a)⟩
  simp only [Bool.false_xor] at copy
  have : (n : ℝ) ≤ s := by exact_mod_cast hn
  exact (((h.trans (zeros y ν)).trans copy).trans (h.symm.frame _)).mono (by linarith)

/-- Computes one truth value onto a wire, and keeps the garbage. -/
theorem test [Bits α] {f : α → Bool} {s : ℕ} (h : HasCirc f s) :
    ∃ (μ : Type) (y : α → μ → Bool) (i : μ), Recodes (s + 1) qubits y ∧ ∀ a, y a i = f a := by
  obtain ⟨n, hn, S, hS, out⟩ := h
  obtain ⟨μ, _, _, y, h, hy⟩ := wires hS
  obtain ⟨i, u, e⟩ := hy _ (out ())
  have copy := xorInto y (fun _ _ => false) (fun a (_ : Unit) => f a) fun _ =>
    ⟨i, i, fun b _ => F2.toBool (u b), fun a => (F2.toBool_ofBool _).symm.trans (congrArg F2.toBool (e a))⟩
  exact ⟨_, _, .inr (), ((h.trans (zeros y Unit)).trans copy).mono (by simpa), by simp⟩

/-- A bijection between registers runs at the cost of recoding its values. -/
theorem runs [Register α] [Register β] {e : α ≃ β} (h : Recodes c qubits fun a => qubits (e a)) :
    Runs c fun _ => basisMap e := by
  obtain ⟨ι, _, _, U, u, v, hU, eq⟩ := h
  have h := hU.realizes_of_eq (fun _ => isIsometry_basisMap e.injective) u v fun _ => ext_ket fun a => by
    simpa only [← mulVec_mulVec, place, basisMap_mulVec_ket] using eq a
  exact Reversible.runs ⟨h, h.inverse (by simp [conjTranspose_basisMap, basisMap_mul_basisMap])⟩

end Recodes
end Shared.Quantum
