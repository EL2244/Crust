import OneHardCode.Hinting.Tables

/-!
# Hidden keys that know the value of a hard function

A scheme *reveals* a function if it needs no side information and its hidden key determines the function's value at the input.
The encryptor is affine in the input, so it never computes this value. Only the simulator does.

Easy functions are revealed for a trivial reason, and the revealed functions are closed under affine maps, sums and tuples. Hard
functions enter in the file `Nesting`.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {𝒦 In In' S S' V L : Type} [Fintype 𝒦] [AddCommGroup In] [AddCommGroup In'] [AddCommGroup S] [AddCommGroup S']
  [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup L] [Module F2 L] {c g g' w w' z z' : ℕ} {ε : ℝ}

/-- A scheme of sizes `w` and `z` needs no side information, and `g` gates compute `value y` from its hidden key. -/
inductive Reveals (V L : Type) [AddCommGroup V] [AddCommGroup L] [Module F2 L] (value : In → S) (g w z : ℕ) (ε : ℝ) : Prop
  | intro (T U X : Type) [AddCommGroup T] [Module F2 T] [Finite T] [AddCommGroup U] [Module F2 U] [Finite U] [Fintype X]
    (D : Decrypt T U X F2 V L) (read : U → S) (sim : In → Law (Run T U X V L)) (sized : Sized D w z) (reads : Ands read g)
    (valid : ∀ y, ∀ r ∈ (sim y).support, r.Valid D 0 ∧ read r.u = value y) (encrypts : Encrypts (z * ε) sim)

/-- An affine function of two keys has two random shares, each of which depends on one key only. -/
theorem two_shares {U U' Z : Type} [AddCommGroup U] [AddCommGroup U'] {f : U × U' → V} (hf : Affine f) (u : U) (u' : U')
    (use : V → V → Z) :
    (law fun share => use (f (u, 0) + share) (share + (f (0, u') + f (0, 0)))) =
      law fun share => use (f (u, u') + share) share := by
  refine Eq.trans ?_ (law_shift (f (0, u') + f (0, 0)) fun share => use (f (u, u') + share) share)
  refine law_congr fun share => congrArg (use · _) ?_
  rw [affine_split hf u u']
  cancel_pairs

namespace Reveals
variable {value value' : In → S}

omit [Module F2 V] [Finite V] in
theorem mono (h : Reveals V L value g w z ε) (hε : 0 ≤ ε) (hg : g ≤ g') (hw : w ≤ w') (hz : z ≤ z') :
    Reveals V L value g' w' z' ε := by
  obtain ⟨T, U, X, D, read, sim, sized, reads, valid, encrypts⟩ := h
  exact ⟨T, U, X, D, read, sim, sized.mono hw hz, reads.mono hg, valid, fun f Y hf => (encrypts f Y hf).mono (by gcongr)⟩

omit [Module F2 V] [Finite V] in
theorem congr (h : Reveals V L value g w z ε) (eq : ∀ y, value' y = value y) : Reveals V L value' g w z ε := funext eq ▸ h

/-- For an easy function, the hidden key is the input, and nothing is encrypted. -/
theorem of_ands [Module F2 In] [Finite In] (h : Ands value g) (hε : 0 ≤ ε) (hw : dim In ≤ w) (hV : dim V ≤ z) :
    Reveals V L value g w z ε := by
  refine ⟨V, In, Fin 0, fun p => (p.1, 0), value, fun y => .pure ⟨y, 0, fun m => m.1⟩, ⟨hw, by simp, hV, .of_affine (by affine)⟩,
    h, fun y r mem => ?_, fun f _ hf => (Oblivious.pure f hf).mono (by positivity)⟩
  rw [Law.support_pure, Finset.mem_singleton] at mem
  subst mem
  exact ⟨⟨(AffineIn.refl _).fst, fun _ => rfl, fun _ a => a.elim0⟩, rfl⟩

omit [Module F2 V] [Finite V] in
/-- Affine maps before and after the function are free. -/
theorem map (h : Reveals V L value g w z ε) (before : In' → In) (after : S → S') (hb : Affine before := by affine)
    (ha : Affine after := by affine) : Reveals V L (fun y => after (value (before y))) g w z ε := by
  obtain ⟨T, U, X, D, read, sim, sized, reads, valid, encrypts⟩ := h
  exact ⟨T, U, X, D, _, fun y => sim (before y), sized, reads.post after ha,
    fun y r mem => (valid _ r mem).imp_right (congrArg after), fun f Y hf => (encrypts f Y hf).comap before hb⟩

/-- Two schemes side by side, with the message shared between them. -/
theorem add (h : Reveals V L value g w z ε) (h' : Reveals V L value' g' w' z' ε) :
    Reveals V L (fun y => value y + value' y) (g + g') (w + w') (z + z') ε := by
  obtain ⟨T, U, X, D, read, sim, ⟨hU, hX, hT, gates⟩, reads, valid, encrypts⟩ := h
  obtain ⟨T', U', X', D', read', sim', ⟨hU', hX', hT', gates'⟩, reads', valid', encrypts'⟩ := h'
  let Input := (T × T') × (U × U') × (X ⊕ X' → F2) × F2
  have left := gates.pre fun p : Input => (p.1.1, p.2.1.1, fun a => p.2.2.1 (.inl a), 0)
  have right := gates'.pre fun p : Input => (p.1.2, p.2.1.2, fun a => p.2.2.1 (.inr a), 0)
  have both := (left.pair right).post fun o => (o.1.1 + o.2.1, Sum.elim o.1.2 o.2.2)
  refine ⟨T × T', U × U', X ⊕ X', _, _,
    fun y => (sim y).bind fun r => (sim' y).bind fun r' => (unif V).map fun share => ⟨(r.u, r'.u), Sum.elim r.x r'.x,
      fun m => (r.put (m.1 + share, fun a => m.2 (.inl a)), r'.put (share, fun a => m.2 (.inr a)))⟩,
    ⟨by simp; omega, by simp; omega, by simp; omega, both⟩, (reads.pre fun u : U × U' => u.1).add (reads'.pre fun u => u.2),
    fun y => always_bind fun r mem => always_bind fun r' mem' => always_map fun share _ => ?valid, fun f Y hf => ?encrypts⟩
  case valid =>
    obtain ⟨⟨put, message, entries⟩, knows⟩ := valid y r mem
    obtain ⟨⟨put', message', entries'⟩, knows'⟩ := valid' y r' mem'
    refine ⟨⟨by dsimp only; affine, fun m => ?_, fun | _, .inl a => entries _ a | _, .inr a => entries' _ a⟩,
      congrArg₂ _ knows knows'⟩
    exact (congrArg₂ _ (message _) (message' _)).trans (add_add_cancel_right _ _)
  case encrypts =>
    have real := Oblivious.bind (unif V) fun share _ =>
      (encrypts (fun u => f (u, 0) + share) (fun a => Y (.inl a)) (by affine)).prod
        (encrypts' (fun u => share + (f (0, u) + f (0, 0))) (fun a => Y (.inr a)) (by affine))
    refine (real.congr fun y => ?_).mono (by push_cast; linarith)
    draws
    exact Draws.second fun r => Draws.second fun r' => two_shares hf r.u r'.u fun m m' =>
      (r.put (m, fun a => r.x a • Y (.inl a)), r'.put (m', fun a => r'.x a • Y (.inr a)))

theorem sum {ι : Type} (s : Finset ι) {value : In → ι → S} (h : ∀ i, Reveals V L (fun y => value y i) g w z ε) (hε : 0 ≤ ε)
    (hV : dim V ≤ z) : Reveals V L (fun y => ∑ i ∈ s, value y i) (s.card * g) (s.card * w) (s.card * z + z) ε := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (of_ands (value := fun _ : Fin 0 → F2 => (0 : S)) (.of_affine (.const 0)) hε (by simp) (by omega)).map
      (fun _ => 0) fun x => x
  | insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.succ_mul, Finset.sum_insert hi]
    exact ((h i).add ih).mono hε (by omega) (by omega) (by omega)

/-- A tuple of at most `c` revealed values is revealed. -/
theorem pi {ι : Type} [Fintype ι] {value : In → ι → S} (tools : Tools 𝒦 c ε) (few : card ι ≤ c)
    (h : ∀ i, Reveals V L (fun y => value y i) z w z ε) (hV : dim V ≤ z) :
    Reveals V L value (c * (c * z)) (c * w) (c * (c * z)) ε := by
  classical
  have := room tools.large z
  have := Nat.mul_le_mul_right z few
  refine ((sum Finset.univ (fun i => (h i).map (fun y => y) fun x j => if j = i then x else 0) tools.nonneg hV).congr
    fun y => funext fun j => by simp [Finset.sum_apply]).mono tools.nonneg ?_ (Nat.mul_le_mul_right w few) ?_ <;>
    rw [Finset.card_univ] <;> omega

end Reveals
end OneHardCode.Hinting
