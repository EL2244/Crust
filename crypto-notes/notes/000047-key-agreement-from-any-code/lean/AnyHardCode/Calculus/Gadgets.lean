import AnyHardCode.Calculus.Logic

/-! # Gadgets

A gadget is the paper's Definition 7.1. The request for `u = 0` is empty, every other request is real, and Bob can relay a
writing of `u` as the request for `u`. Every gadget gives a derivation: Bob makes the request for `u - β` for each `β`, so
that he receives all but one of Alice's secrets, and a suitable sum of these is `ρ + s u`. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {F : Type} [Field F] [Fintype F] [Coded F] {M Q R : Type} [Coded M] [Coded Q] [Coded R] [Finite Q] [Finite R]

/-- The three conditions on a gadget from `A` to `B`. -/
structure IsGadget (A B : Line F) (ask : F → Law (M × Q)) (relay : A.Data → Law Q) (reply : F → Q → Law R)
    (read : M → R → Law B.Data) : Prop where
  hide : ∀ z ∈ (ask 0).support, ∀ σ, reply σ z.2 = reply 0 z.2
  hold : ∀ u ≠ 0, ∀ z ∈ (ask u).support, ∀ σ, ∀ r ∈ (reply σ z.2).support, ∀ d ∈ (read z.1 r).support, B.Holds σ d
  relay : ∀ u d, A.Holds u d → relay d = (ask u).map Prod.snd

open Classical in
/-- Uniform field elements, one for each `β`, that add up to `s`. -/
@[efficient] def summands (s : F) : Law (F → F) := (Gate.any F F).sharings (fun β => if β = 0 then 1 else 0) s

theorem sum_summands {s : F} {σ : F → F} (h : σ ∈ (summands s).support) : ∑ β, σ β = s :=
  Gate.shares_any.1 (Gate.shares_of_mem (by classical simp) h)

open Classical in
theorem summands_bind {X : Type} (s β₀ : F) (f : (F → F) → Law X) :
    (summands s).bind f = (summands 0).bind fun σ => f fun β => (if β = β₀ then s else 0) + σ β := by
  conv_lhs => rw [← add_zero s]
  exact (Gate.sharings_shift (by simp) ..).symm

open Classical in
/-- One copy of the gadget for each field element. -/
def Round.ofGadget (A B : Line F) (ask : F → Law (M × Q)) (relay : A.Data → Law Q) (reply : F → Q → Law R)
    (read : M → R → Law B.Data) (gadget : IsGadget A B ask relay reply read) : Round F where
  premise := A
  conclusion := ⋁ _ : F, B
  Memo := F × (F → M)
  Request := Tuple fun _ : F => Q
  Reply := F × Tuple fun _ : F => R
  ask u := (Law.pi fun β => ask (u - β)).map fun z => ((u, fun β => (z β).1), ⟨fun β => (z β).2⟩)
  relay d := (Law.pi fun β : F => (A.rewrite 1 (-β) d).bind fun d => relay d).map fun q => ⟨q⟩
  reply s ρ q := (summands (if s then 1 else 0)).bind fun σ =>
    (Law.pi fun β => reply (σ β) (q.get β)).map fun r => (ρ + ∑ β, β * σ β, ⟨r⟩)
  read m r := (Law.pi fun β =>
    if m.1 = β then B.write 0 else (read (m.2 β) (r.2.get β)).bind fun d => B.rewrite (m.1 - β) 0 d).map
      fun d => join _ (fun _ => B) r.1 d
  relay_eq {u d} h := by
    have one (β : F) : ((A.rewrite 1 (-β) d).bind fun d => relay d) = (ask (u - β)).map Prod.snd := by
      rw [A.rewrite_eq h, one_mul, ← sub_eq_add_neg]
      exact (Law.bind_congr_support _ (gadget.relay _)).trans (Law.bind_const ..)
    simp only [one, Law.pi_map, Law.map_map]
  hide {u _ _} h ρ := by
    simp only [Law.mem_support_map, Law.mem_support_pi, Prod.mk.injEq] at h
    obtain ⟨z, asked, -, rfl⟩ := h
    have empty := gadget.hide (z u) (by simpa using asked u)
    refine (summands_bind 1 u _).trans (Law.bind_congr _ fun σ => ?_)
    have same (β : F) : reply ((if β = u then 1 else 0) + σ β) (z β).2 = reply (σ β) (z β).2 := by
      rcases eq_or_ne β u with rfl | ne
      · rw [empty, empty (σ β)]
      · rw [ite_eq_right ne, zero_add]
    simp [same, mul_add, Finset.sum_add_distrib, add_assoc]
  hold {u _ _} h ρ _ hr _ hd := by
    simp only [Law.mem_support_bind, Law.mem_support_map, Law.mem_support_pi, Prod.mk.injEq] at h hr hd
    obtain ⟨z, asked, rfl, rfl⟩ := h
    obtain ⟨σ, drawn, r, replied, rfl⟩ := hr
    obtain ⟨d, hd, rfl⟩ := hd
    have sum : ∑ β, σ β = 0 := sum_summands drawn
    refine holds_join (c := fun β => (u - β) * σ β) ?_ fun β => ?_
    · simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum]
    · rcases eq_or_ne u β with rfl | ne
      · simpa using hd u
      · obtain ⟨d', read, scaled⟩ := Law.mem_support_bind.1 (by simpa only [ite_eq_right ne] using hd β)
        exact (gadget.hold _ (sub_ne_zero.2 ne) _ (asked β) _ _ (replied β) _ read).rewrite scaled

efficient Round.ofGadget by constructor <;> by_parts

/-- **A gadget gives a derivation.** -/
@[efficient] def ofGadget (A B : Line F) (ask : F → Law (M × Q)) (relay : A.Data → Law Q) (reply : F → Q → Law R)
    (read : M → R → Law B.Data) (gadget : IsGadget A B ask relay reply read) : A ⊢ B :=
  .ofRound (.ofGadget A B ask relay reply read gadget) rfl rfl ≫ contract F B

variable {ι κ : Type} [Fintype ι] [Coded ι] [Fintype κ] [Coded κ]

/-- **The standard round.** Bob writes a sharing `c` of his own. On each rail `k`, Alice returns an affine function of the
share `source k`, whose slope and offset she draws from `offer σ`. If `c` is a sharing of 0, the values on the rails must
not depend on her secret. Otherwise Bob, who knows `c`, must be able to make a writing of her secret from them. -/
@[efficient] def standardRound (Ξ : Gate F ι) (A : ι → Line F) (B : Line F) (one : ι → F) (witness : Ξ.Shares 1 one)
    (source : κ → ι) (offer : F → Law (κ → F × F)) (finish : F → (ι → F) → (∀ k, (A (source k)).Data) → Law B.Data)
    (privacy : ∀ c, Ξ.Shares 0 c → ∀ σ, ((offer σ).map fun o k => (o k).1 * c (source k) + (o k).2) =
      (offer 0).map fun o k => (o k).1 * c (source k) + (o k).2)
    (correctness : ∀ u ≠ 0, ∀ c, Ξ.Shares u c → ∀ σ, ∀ o ∈ (offer σ).support, ∀ r,
      (∀ k, (A (source k)).Holds ((o k).1 * c (source k) + (o k).2) (r k)) → ∀ d ∈ (finish u c r).support, B.Holds σ d) :
    gate Ξ A ⊢ B :=
  ofGadget (gate Ξ A) B
    (fun u => (Ξ.sharings one u).bind fun c => (Law.pi fun i => (A i).write (c i)).map fun d => ((u, c), Tuple.mk d))
    (fun d => (Ξ.sharings one (inClear d)).bind fun c =>
      (Law.pi fun i => (A i).rewrite 1 (c i) (part d i)).map fun d => Tuple.mk d)
    (fun σ q => (offer σ).bind fun o =>
      (Law.pi fun k => (A (source k)).rewrite (o k).1 (o k).2 (q.get (source k))).map fun r => Tuple.mk r)
    (fun m r => finish m.1 m.2 r.get)
    { hide z h σ := by
        simp only [Law.mem_support_bind, Law.mem_support_map, Law.mem_support_pi] at h
        obtain ⟨c, drawn, d, holds, rfl⟩ := h
        simp only [fun i => (A i).rewrite_eq (holds i)]
        exact congrArg (Law.bind · fun w => (Law.pi fun k => (A (source k)).write (w k)).map Tuple.mk)
          (privacy c (Gate.shares_of_mem witness drawn) σ)
      hold u real z h σ _ hr := by
        simp only [Law.mem_support_bind, Law.mem_support_map, Law.mem_support_pi] at h hr
        obtain ⟨c, drawn, d, holds, rfl⟩ := h
        obtain ⟨o, offered, r, replied, rfl⟩ := hr
        exact correctness u real c (Gate.shares_of_mem witness drawn) σ o offered r fun k =>
          Line.Holds.rewrite (holds _) (replied k) rfl
      relay u d h := by
        obtain ⟨c, shares, holds⟩ := holds_parts h
        simp only [fun i => (A i).rewrite_eq (holds i), one_mul]
        exact (Gate.sharings_shift shares one _ fun c => (Law.pi fun i => (A i).write (c i)).map Tuple.mk).trans
          (by rw [sub_add_cancel]; rfl) }

end AnyHardCode
