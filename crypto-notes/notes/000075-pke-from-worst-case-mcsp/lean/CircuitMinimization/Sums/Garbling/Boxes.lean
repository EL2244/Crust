import CircuitMinimization.Sums.Garbling.Tools

/-! # A pair of boxes for every hidden bit

Each of the two labels of a hidden bit encrypts one payload. Whoever has the selected labels opens one box of each pair, and the
contents of the other boxes do not matter. -/

noncomputable section
namespace CircuitMinimization.Sums.Garbling
open Pke Finset
open Pke.Kdm (Str)

variable (C : Cipher) (A : Type) [AddCommGroup A] [Bits A] [LinearBits A] [Finite A]

/-- The ciphertexts for messages from A. -/
def Box : Str := (C.on (.of A)).Ct
def BoxCoins : Coins := (C.on (.of A)).Ω

theorem len_box : len (Box C A) ≤ C.t * (len A + 1) := (C.on (.of A)).short

variable {C A} {X : Type} [Fintype X]

def box (ω : BoxCoins C A) (p : C.Key × A) : Box C A := (C.on (.of A)).enc ω p
def unbox (p : C.Key × Box C A) : A := (C.on (.of A)).dec p

theorem unbox_box (ω : BoxCoins C A) (k : C.Key) (a : A) : unbox (k, box ω (k, a)) = a := (C.on (.of A)).correct ω k a

theorem circ_unbox : HasCirc (unbox (C := C) (A := A)) (C.t * (len A + 1)) := (C.on (.of A)).circuit

/-- The payloads P, each under its label. -/
def boxes (ω : X → F2 → BoxCoins C A) (Y : X → F2 → C.Key) (P : X → F2 → A) : X → F2 → Box C A :=
  fun a b => box (ω a b) (Y a b, P a b)

theorem shift_boxes {α : Type} [Bits α] (ω : X → F2 → BoxCoins C A) {Y : α → X → F2 → C.Key} {P : α → X → F2 → A}
    (hY : IsShift Y) (hP : IsShift P) : IsShift fun z => boxes ω (Y z) (P z) :=
  .pi fun a => .pi fun b => ((C.on (.of A)).shift (ω a b)).comp
    (((IsShift.apply b).comp ((IsShift.apply a).comp hY)).prodMk ((IsShift.apply b).comp ((IsShift.apply a).comp hP)))

/-- If the labels that x does not select are uniform, both boxes of a pair might as well hold the selected payload. -/
theorem boxes_hide (x : X → F2) (Λ : X → C.Key) (P : X → F2 → A) :
    C.Near (Fintype.card X * (2 * (C.t * (len A + 1))))
      (law fun p : (X → F2 → BoxCoins C A) × (X → F2 → C.Key) => boxes p.1 (plant₂ Λ x p.2) P)
      (law fun p : (X → F2 → BoxCoins C A) × (X → F2 → C.Key) => boxes p.1 (plant₂ Λ x p.2) fun a _ => P a (x a)) := by
  have entry (a : X) (b : F2) : C.Near (C.t * (len A + 1))
      (law fun p : BoxCoins C A × C.Key => box p.1 (if b = x a then Λ a else p.2, P a b))
      (law fun p : BoxCoins C A × C.Key => box p.1 (if b = x a then Λ a else p.2, P a (x a))) := by
    by_cases selected : b = x a
    · exact .of_eq (by rw [selected])
    · simp only [ite_eq_right selected]
      exact (C.on (.of A)).secure _ _
  refine (near_of (Cipher.Near.pi fun a => Cipher.Near.pi (entry a)) ?_ ?_).mono (by rw [ZMod.card])
  all_goals exact rearrange (fun p a b => (p.1 a b, p.2 a b)) fun q => (fun a b => (q a b).1, fun a b => (q a b).2)

/-- The same for uniform labels, when the selected ones are shown. -/
theorem boxes_hide_given (x : X → F2) (P : X → F2 → A) :
    C.Near (Fintype.card X * (2 * (C.t * (len A + 1))))
      (law fun p : (X → F2 → BoxCoins C A) × (X → F2 → C.Key) => (fun a => p.2 a (x a), boxes p.1 p.2 P))
      (law fun p : (X → F2 → BoxCoins C A) × (X → F2 → C.Key) => (fun a => p.2 a (x a), boxes p.1 p.2 fun a _ => P a (x a))) :=
  near_of (near_mix fun Λ : X → C.Key => near_map (boxes_hide x Λ P) (fun c => (Λ, c)) (by fun_prop))
    (selected_first (fun _ => x) fun ω Λ Y => (Λ, boxes ω Y P))
    (selected_first (fun _ => x) fun ω Λ Y => (Λ, boxes ω Y fun a _ => P a (x a)))

end CircuitMinimization.Sums.Garbling
