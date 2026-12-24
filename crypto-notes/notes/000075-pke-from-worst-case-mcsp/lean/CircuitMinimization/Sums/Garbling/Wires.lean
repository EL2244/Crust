import CircuitMinimization.Sums.Garbling.Delivery

/-! # Sums of functions of single wires

These sums can be delivered if the wires are inputs, by sharing the constant term among them. They can still be delivered after a gate
is added. The gate gets two fresh labels and a pair of boxes, and its selected label is encoded by functions of its two input wires. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums.Garbling
open Pke Finset
open Pke.Kdm (Str)

/-- F is a sum of terms, each of which depends on a single wire in S. -/
inductive SumOver {W A : Type} [Add A] (S : Set (W → F2)) : (W → A) → Prop
  | const (a : A) : SumOver S fun _ => a
  | wire {w : W → F2} (member : w ∈ S) (P : F2 → A) : SumOver S fun x => P (w x)
  | add {F G : W → A} : SumOver S F → SumOver S G → SumOver S fun x => F x + G x

namespace SumOver
variable {W A B : Type} [AddCommGroup A] [AddCommGroup B] {S : Set (W → F2)} {F : W → A} {G : W → B}

theorem map (h : SumOver S F) (f : A → B) (additive : ∀ a a', f (a + a') = f a + f a') : SumOver S fun x => f (F x) := by
  induction h with
  | const a => exact const (f a)
  | wire member P => exact wire member fun b => f (P b)
  | add _ _ left right => simpa only [additive] using add left right

theorem pair (hF : SumOver S F) (hG : SumOver S G) : SumOver S fun x => (F x, G x) := by
  have h := add (hF.map (fun a => (a, (0 : B))) fun _ _ => Prod.ext rfl (add_zero 0).symm)
    (hG.map (fun b => ((0 : A), b)) fun _ _ => Prod.ext (add_zero 0).symm rfl)
  rwa [show (fun x => (F x, G x)) = fun x => (F x, 0) + (0, G x) from
    funext fun x => Prod.ext (add_zero _).symm (zero_add _).symm]

theorem split {g : W → F2} (h : SumOver (insert g S) F) :
    ∃ (F₀ : W → A) (P : F2 → A), SumOver S F₀ ∧ ∀ x, F x = F₀ x + P (g x) := by
  induction h with
  | const a => exact ⟨_, fun _ => 0, const a, fun x => (add_zero _).symm⟩
  | wire member P =>
    rcases Set.mem_insert_iff.1 member with rfl | member
    · exact ⟨_, P, const 0, fun x => (zero_add _).symm⟩
    · exact ⟨_, fun _ => 0, wire member P, fun x => (add_zero _).symm⟩
  | add _ _ left right =>
    obtain ⟨F₀, P, hF, eF⟩ := left
    obtain ⟨G₀, Q, hG, eG⟩ := right
    exact ⟨_, fun b => P b + Q b, add hF hG, fun x => (congrArg₂ (· + ·) (eF x) (eG x)).trans (add_add_add_comm ..)⟩

theorem of_inputs {X : Type} [Fintype X] {F : (X → F2) → A} (h : SumOver (inputs (X → F2)) F) :
    ∃ (c : A) (P : X → F2 → A), ∀ x, F x = c + ∑ a, P a (x a) := by
  classical
  induction h with
  | const c => exact ⟨c, fun _ _ => 0, by simp⟩
  | wire member P =>
    obtain ⟨⟨a, _⟩ | b, rfl⟩ := mem_inputs_iff.1 member
    · exact ⟨0, fun a' b => if a' = a then P b else 0, fun x => show P (x a) = _ by simp⟩
    · exact ⟨P b, fun _ _ => 0, fun x => show P b = _ by simp⟩
  | add _ _ left right =>
    obtain ⟨c, P, eF⟩ := left
    obtain ⟨d, Q, eG⟩ := right
    refine ⟨c + d, fun a b => P a b + Q a b, fun x => (congrArg₂ (· + ·) (eF x) (eG x)).trans ?_⟩
    rw [sum_add_distrib, add_add_add_comm]

end SumOver

variable {C : Cipher} {X A : Type} [Fintype X] [AddCommGroup A] [Bits A] [LinearBits A] [Finite A] {y : ℕ}

theorem deliver_inputs (large : 24 ≤ y) (hX : Fintype.card X ≤ y) (hA : len A ≤ y) (ht : C.t ≤ y) :
    Nonempty (Delivery C (SumOver (A := A) (inputs (X → F2))) (y ^ 4 + y ^ 4)) := by
  obtain ⟨G⟩ := deliver_payloads (C := C) large hX hA ht
  refine G.encode (X → A) (fun p : (X → F2) × (X → A) × A => p.2.2 + ∑ a, p.2.1 a) (fun (R : X → A) _ m => (R, m + ∑ a, R a))
    (fun _ _ => by fun_prop) (fun _ _ _ => LinearBits.add_add_cancel_right ..) (by monomial_bound large) ?_ fun F sum => ?_
  · refine ((wires fun p : (X → F2) × (X → A) × A => p.2.2).add
      (HasCirc.sum univ fun (a : X) _ => wires fun p : (X → F2) × (X → A) × A => p.2.1 a)).mono ?_
    count_bits
    monomial_bound large
  · obtain ⟨c, P, value⟩ := sum.of_inputs
    refine ⟨fun R x a => P a (x a) + R a, fun R => c + ∑ a, R a, fun R => ⟨fun a b => P a b + R a, rfl⟩, fun x => .of_eq ?_⟩
    refine translate (fun a => P a (x a)) fun R => Prod.ext rfl ?_
    show c + ∑ a, R a = F x + ∑ a, (P a (x a) + R a)
    rw [value, sum_add_distrib, add_assoc, LinearBits.add_add_cancel_left]

/-- Adding the gate op(a, b), with the labels K. The pair u = r + K (op a 0) + K (op a 1) and v = K (op a 0) + b r reveals its selected
label v + b u and nothing else. -/
theorem Delivery.gate {S : Set ((X → F2) → F2)} {cost : ℕ} (G : Delivery C (SumOver (A := A × C.Key × C.Key) S) cost)
    (op : F2 → F2 → F2) {a b : (X → F2) → F2} (ha : a ∈ S) (hb : b ∈ S) (ca : HasCirc a y) (cb : HasCirc b y) (large : 24 ≤ y)
    (hA : len A ≤ y) (ht : C.t ≤ y) :
    Nonempty (Delivery C (SumOver (A := A) (insert (fun x => op (a x) (b x)) S)) (cost + y ^ 4)) := by
  have hlam : C.lam ≤ y := C.lam_le.trans ht
  have hB : len (Box C A) ≤ y ^ 3 := (len_box C A).trans (by monomial_bound large)
  refine G.encode (((Unit → F2 → BoxCoins C A) × (Unit → F2 → C.Key)) × A × C.Key)
    (fun p : (X → F2) × (A × C.Key × C.Key) × (Unit → F2 → Box C A) =>
      p.2.1.1 + unbox (p.2.1.2.2 + when (b p.1) p.2.1.2.1, p.2.2 () (op (a p.1) (b p.1))))
    (fun (ξ : ((Unit → F2 → BoxCoins C A) × (Unit → F2 → C.Key)) × A × C.Key) x m =>
      ((m + ξ.2.1, ξ.2.2, ξ.1.2 () (op (a x) (b x)) + when (b x) ξ.2.2), boxes ξ.1.1 ξ.1.2 fun _ _ => ξ.2.1))
    (fun _ _ => by fun_prop) (fun ξ x m => ?_) (by count_bits; monomial_bound large) ?_ fun F sum => ?_
  · simp only [boxes, LinearBits.add_add_cancel_right, unbox_box]
  · have x := wires fun p : (X → F2) × (A × C.Key × C.Key) × (Unit → F2 → Box C A) => p.1
    have label := (wires fun p : (X → F2) × (A × C.Key × C.Key) × (Unit → F2 → Box C A) => p.2.1.2.2).add
      (circ_when (cb.comp x) (wires fun p => p.2.1.2.1))
    have content := circ_unbox.comp (label.prodMk (circ_choose (wires fun p => p.2.2 ()) ((ca.op op cb).comp x)))
    refine ((wires fun p : (X → F2) × (A × C.Key × C.Key) × (Unit → F2 → Box C A) => p.2.1.1).add content).mono ?_
    count_bits
    monomial_bound large
  · obtain ⟨F₀, P, rest, value⟩ := sum.split
    refine ⟨fun ω x => (F₀ x + ω.2.1, ω.1.2 () (op (a x) 0) + ω.1.2 () (op (a x) 1) + ω.2.2,
        ω.1.2 () (op (a x) 0) + when (b x) ω.2.2), fun ω => boxes ω.1.1 ω.1.2 fun _ c => P c + ω.2.1, fun ω => ?_, fun x => ?_⟩
    · exact (rest.add (.const _)).pair ((SumOver.wire ha fun c => ω.1.2 () (op c 0) + ω.1.2 () (op c 1) + ω.2.2).pair
        ((SumOver.wire ha fun c => ω.1.2 () (op c 0)).add (.wire hb fun c => when c ω.2.2)))
    have hidden := near_mix fun ρ : A × C.Key =>
      near_map (boxes_hide_given (C := C) (fun _ : Unit => op (a x) (b x)) fun _ c => P c + (P (op (a x) (b x)) + ρ.1))
        (fun e => ((F x + ρ.1, ρ.2, e.1 () + when (b x) ρ.2), e.2)) (by fun_prop)
    simp only [LinearBits.add_add_cancel_left] at hidden
    refine (near_of hidden (Eq.trans ?_ (law_equiv (Equiv.prodComm _ _) _)) (rearrange (fun p => (p.2, p.1)) fun p => (p.2, p.1))).mono
      (by count_bits; monomial_bound large)
    refine one_time_pad (fun ξ => (P (op (a x) (b x)), ξ.2 () (op (a x) 0) + ξ.2 () (op (a x) 1))) fun ξ ρ =>
      Prod.ext (Prod.ext ?_ (Prod.ext rfl ?_)) ?_
    · show F₀ x + ρ.1 = F x + (P (op (a x) (b x)) + ρ.1)
      rw [value, add_assoc, LinearBits.add_add_cancel_left]
    · show ξ.2 () (op (a x) 0) + when (b x) ρ.2 =
        ξ.2 () (op (a x) (b x)) + when (b x) (ξ.2 () (op (a x) 0) + ξ.2 () (op (a x) 1) + ρ.2)
      rcases F2.eq_zero_or_one (b x) with h | h <;> rw [h] <;> cancel_pairs
    · exact congrArg (boxes ξ.1 ξ.2) (funext₂ fun _ c => congrArg (P c + ·) (LinearBits.add_add_cancel_left ..).symm)

end CircuitMinimization.Sums.Garbling
