import EKEM.Costs.Data
import EKEM.Straight.Duals

/-! # Computations that may abort

A straight line cannot stop. After an abort it goes on with meaningless bits, and the result is cleared at the end. -/

noncomputable section
namespace EKEM
open Complexity

/-- A computation on some of the inputs can be run on all of them. -/
theorem Stores.lift {X Y : Type} (e : Y → X) {A : Set (X → F2)} {B T : Set (Y → F2)} {t : ℕ} (h : Stores B t T)
    (hA : ∀ b ∈ B, ∃ a ∈ A, ∀ y, a (e y) = b y) : ∃ S, Stores A t S ∧ ∀ b ∈ T, ∃ a ∈ S, ∀ y, a (e y) = b y := by
  induction h with
  | start => exact ⟨A, .start, hA⟩
  | products a b _ ha hb ih =>
    obtain ⟨S, hS, mem⟩ := ih
    choose up mem eq using mem
    refine ⟨_, hS.products _ _ (fun i => mem _ (ha i)) fun i => mem _ (hb i), ?_⟩
    rintro c (rfl | hc)
    exacts [⟨_, .inl rfl, fun y => by simp only [eq]⟩, ⟨_, .inr (mem c hc), eq c hc⟩]
  | lookups u v short _ hu hv ih =>
    obtain ⟨S, hS, mem⟩ := ih
    choose up mem eq using mem
    refine ⟨_, hS.lookups _ _ short (fun i j => mem _ (hu i j)) fun i j => mem _ (hv i j), ?_⟩
    rintro c (hc | ⟨p, rfl⟩)
    exacts [⟨_, .inl (mem c hc), eq c hc⟩, ⟨_, .inr ⟨p, rfl⟩, fun y => by simp only [eq]⟩]

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {s t : ℕ}

theorem straight_argument {p : α × β → Prop} : Straight (fun x : Subtype p => x.1.1) 0 := .free _

theorem straight_result {p : α × β → Prop} : Straight (fun x : Subtype p => x.1.2) 0 := .free _

namespace Straight

/-- Test `p` and abort if it fails. The rest of the computation may assume it. -/
theorem guard {p : α → Prop} {f : α → Option β} (hp : Straight p s) (none : ∀ x, ¬ p x → f x = none)
    (hf : Straight (fun x : Subtype p => f x.1) t) : Straight f (s + t + (3 * len β + 10)) := by
  classical
  obtain ⟨r, hr, T, hT, out⟩ := hf
  obtain ⟨S, hS, mem⟩ := hT.lift Subtype.val (A := inputs α) <| by
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨_, bit_mem_inputs (α := α) j, fun _ => rfl⟩, ⟨_, const_mem_inputs (α := α) c, fun _ => rfl⟩]
  choose g mem eq using fun j => mem _ (out j)
  obtain ⟨r, hr, S, hS, out⟩ :=
    hp.ite (show Straight (fun x j => g j x) t from ⟨r, hr, S, hS, fun j => mem j.1⟩) (const fun _ => 0)
  refine ⟨r, by simp only [len_fun, card_idx, Cryptography.len_option, len_F2] at hr; omega, S, hS, fun j => ?_⟩
  convert out ⟨j, ()⟩ using 2 with x
  dsimp only
  split_ifs with h
  · exact (eq j ⟨x, h⟩).symm
  · rw [none x h]; rfl

/-- Go on with the result of a computation that did not abort. -/
theorem optionBind {o : α → Option β} {f : α → β → Option γ} (ho : Straight o s)
    (hf : Straight (fun p : {p : α × β // o p.1 = some p.2} => f p.1.1 p.1.2) t) :
    Straight (fun x => (o x).bind (f x)) (s + t + (3 * len γ + 14)) := by
  have test := (free fun p : {p : α × Option β // o p.1 = p.2} => p.1.2.isSome).small (· = true)
  have value : Straight (fun p : {p : {p : α × Option β // o p.1 = p.2} // p.1.2.isSome = true} =>
      (p.1.1.1, p.1.1.2.get p.2)) 0 := by
    refine free _ (.prodMk (by fun_prop) fun j => ?_)
    convert bit_mem_inputs (α := {p : {p : α × Option β // o p.1 = p.2} // p.1.2.isSome = true})
      (Sum.inr (Sum.inr j)) using 2 with p
    obtain ⟨⟨⟨x, _ | y⟩, _⟩, h⟩ := p
    exacts [absurd h (by simp), rfl]
  have rest : Straight (fun p : {p : α × Option β // o p.1 = p.2} => p.1.2.bind (f p.1.1)) _ :=
    test.guard (fun p h => by rw [Option.not_isSome_iff_eq_none.1 h]; rfl) <|
      (hf.comp (value.subtype (p := fun p => o p.1 = some p.2) fun p => p.1.2.trans (Option.some_get p.2).symm)).congr
        fun p => congrArg (·.bind (f p.1.1.1)) (Option.some_get p.2)
  exact (rest.comp (((free fun x : α => x).pair ho).subtype fun _ => rfl)).mono (by add_up)

theorem optionMap {o : α → Option β} {f : α → β → γ} (ho : Straight o s)
    (hf : Straight (fun p : {p : α × β // o p.1 = some p.2} => f p.1.1 p.1.2) t) :
    Straight (fun x => (o x).map (f x)) (s + t + (3 * len γ + 14)) :=
  (ho.optionBind (f := fun x y => some (f x y)) (hf.then_free some)).congr fun x => by cases o x <;> rfl

theorem optionApply {o : α → Option β} {f : β → γ} (ho : Straight o s) (hf : Straight f t) :
    Straight (fun x => (o x).map f) (s + t + (3 * len γ + 14)) :=
  (ho.optionMap (f := fun _ => f) (hf.comp (free fun p : {p : α × β // o p.1 = some p.2} => p.1.2))).mono (by omega)

/-- Abort if either of two computations does. -/
theorem optionPair {o : α → Option β × Option γ} (ho : Straight o s) :
    Straight (fun x => (o x).1.bind fun y => (o x).2.map (y, ·)) (s + (6 * (len β + len γ) + 28)) := by
  have second := (free fun p : {p : (Option β × Option γ) × β // p.1.1 = some p.2} => p.1.1.2).optionMap
    (f := fun p z => (p.1.2, z)) (t := 0) (free _)
  have both := ((free fun o : Option β × Option γ => o.1).optionBind (f := fun o y => o.2.map (y, ·)) second).comp ho
  exact both.mono (by add_up)

/-- To find the solution of a condition, compute the only possible one and test it. -/
theorem solution {P : α → β → Prop} {f : α → β} (hf : Straight f s) (hP : Straight (fun x => P x (f x)) t)
    (only : ∀ x y, P x y → y = f x) : Straight (fun x => solution (P x)) (s + t + (3 * len β + 10)) :=
  (hP.guard (fun x h => solution_eq_none.2 fun y hy => h (only x y hy ▸ hy))
    (((hf.comp (free Subtype.val)).then_free some).congr fun x =>
      (solution_eq_some x.2 (only x.1)).symm)).mono (by omega)

end Straight

end EKEM
