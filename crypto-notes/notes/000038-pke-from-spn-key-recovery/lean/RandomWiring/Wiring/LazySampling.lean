import RandomWiring.Gadget.Defs
import Shared.Probability.Basic

/-!
# Lazy sampling of a wiring

A wiring pairs the inputs of the columns with their outputs. If the partners of some ports have been revealed, then the
partner of any other port is uniform among the free ports of the opposite kind. This file proves that, and two
consequences: a port is unlikely to have its partner in a small set, and two large sets of free ports are likely to be
joined by a wire.
-/

noncomputable section
namespace RandomWiring.Exploration
open Finset

variable {a h : ℕ}

/-- A port of a column. -/
abbrev Socket (a h : ℕ) : Type := Fin h × Port a

/-- The input with the given column and number. -/
def input (v : Position a h) : Socket a h := (v.1, .inl v.2)

/-- The output that writes the wire `v`. -/
def output (v : Position a h) : Socket a h := (v.1, .inr v.2)

theorem input_injective : (input : Position a h → _).Injective := Function.injective_id.prodMap Sum.inl_injective

theorem output_injective : (output : Position a h → _).Injective := Function.injective_id.prodMap Sum.inr_injective

@[simp] theorem input_ne_output (u v : Position a h) : input u ≠ output v := by simp [input, output]

@[simp] theorem output_ne_input (u v : Position a h) : output u ≠ input v := by simp [input, output]

theorem input_or_output (x : Socket a h) : (∃ v, x = input v) ∨ ∃ v, x = output v := by
  obtain ⟨y, j | i⟩ := x
  exacts [.inl ⟨(y, j), rfl⟩, .inr ⟨(y, i), rfl⟩]

theorem mate_input (W : Wiring a h) (v : Position a h) : W.mate (input v) = output (W v) := rfl

theorem mate_output (W : Wiring a h) (v : Position a h) : W.mate (output v) = input (W.symm v) := rfl

theorem mate_mate (W : Wiring a h) (x : Socket a h) : W.mate (W.mate x) = x := Wiring.mate_symm rfl

theorem isLeft_mate (W : Wiring a h) (x : Socket a h) : (W.mate x).2.isLeft = !x.2.isLeft := by
  obtain ⟨y, j | i⟩ := x <;> rfl

/-- Exchanging two ports of the same kind permutes the wirings. -/
theorem exists_exchange {e e' : Socket a h} (same : e.2.isLeft = e'.2.isLeft) :
    ∃ Φ : Wiring a h ≃ Wiring a h,
      ∀ (W : Wiring a h) x, Wiring.mate (Φ W) x = Equiv.swap e e' (W.mate (Equiv.swap e e' x)) := by
  obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := input_or_output e <;> obtain ⟨u', rfl⟩ | ⟨u', rfl⟩ := input_or_output e'
  · have other (v) : Equiv.swap (input u) (input u') (output v) = output v :=
      Equiv.swap_apply_of_ne_of_ne (output_ne_input _ _) (output_ne_input _ _)
    refine ⟨Equiv.mulRight (Equiv.swap u u'), fun W x => ?_⟩
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := input_or_output x <;>
      simp only [other, input_injective.swap_apply, mate_input, mate_output] <;> rfl
  · cases same
  · cases same
  · have other (v) : Equiv.swap (output u) (output u') (input v) = input v :=
      Equiv.swap_apply_of_ne_of_ne (input_ne_output _ _) (input_ne_output _ _)
    refine ⟨Equiv.mulLeft (Equiv.swap u u'), fun W x => ?_⟩
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := input_or_output x <;>
      simp only [other, output_injective.swap_apply, mate_input, mate_output] <;> rfl

/-- All inputs, for `true`, or all outputs, for `false`. -/
def ofKind (a h : ℕ) (kind : Bool) : Finset (Socket a h) := univ.image (if kind then input else output)

theorem mem_ofKind {kind : Bool} {x : Socket a h} : x ∈ ofKind a h kind ↔ x.2.isLeft = kind := by
  obtain ⟨y, j | i⟩ := x <;> cases kind <;> simp [ofKind, input, output]

theorem card_ofKind (kind : Bool) : #(ofKind a h kind) = h * a := by
  cases kind <;> simp [ofKind, card_image_of_injective, input_injective, output_injective]

/-! ## Revealing a part of the wiring -/

/-- The two wirings give the ports in `K` the same partners. -/
abbrev Agree (K : Finset (Socket a h)) (W₀ W : Wiring a h) : Prop := Set.EqOn W.mate W₀.mate K

/-- The set `K` contains the partners of its members. -/
abbrev MateClosed (W : Wiring a h) (K : Finset (Socket a h)) : Prop := Set.MapsTo W.mate K K

/-- A uniform wiring, given that the ports in `K` have their partners in `W₀`. -/
def given (K : Finset (Socket a h)) (W₀ : Wiring a h) : Law (Wiring a h) := (unif _).cond (Agree K W₀)

variable {K K' : Finset (Socket a h)} {W₀ W : Wiring a h}

/-- The revealed ports still contain their partners after some more wires are revealed. -/
theorem MateClosed.reveal (closed : MateClosed W₀ K) (agree : Agree K W₀ W) (closed' : MateClosed W K') :
    MateClosed W (K ∪ K') := by
  simpa only [MateClosed, coe_union] using (closed.congr agree.symm).union_union closed'

theorem mateClosed_pair (W : Wiring a h) (x : Socket a h) : MateClosed W {x, W.mate x} := by
  simp [Set.MapsTo, mate_mate]

theorem pr_agree_pos : 0 < (unif _).pr (Agree K W₀) := pr_unif_pos ⟨W₀, Set.eqOn_refl _ _⟩

theorem mem_support_given : W ∈ (given K W₀).support ↔ Agree K W₀ W := by
  simp [given, Law.mem_support_cond pr_agree_pos]

theorem agree_of_mem_given (mem : W ∈ (given (K ∪ K') W₀).support) : Agree K' W₀ W :=
  (mem_support_given.1 mem).mono (by simp)

/-- The wiring can be drawn in two stages, of which the first reveals the ports in `reveal W`. This set may depend on
the wiring, but only through what it reveals. -/
theorem ex_reveal (reveal : Wiring a h → Finset (Socket a h))
    (stopping : ∀ W W', Agree (reveal W) W W' → reveal W' = reveal W) (φ : Wiring a h → ℝ) :
    (given K W₀).ex φ = (given K W₀).ex fun W₁ => (given (K ∪ reveal W₁) W₁).ex φ := by
  rw [← (given K W₀).ex_ex_cond (fun W => Agree (K ∪ reveal W) W) fun _ => φ, Law.ex_map]
  refine Law.ex_congr_support _ fun W₁ mem => ?_
  rw [mem_support_given] at mem
  have possible : ∃ W, Agree K W₀ W ∧ Agree (K ∪ reveal W) W = Agree (K ∪ reveal W₁) W₁ := ⟨W₁, mem, rfl⟩
  rw [given, Law.cond_cond (pr_unif_pos possible), given]
  refine congrArg (fun E => ((unif (Wiring a h)).cond E).ex φ) (funext fun W => propext ⟨?_, fun agree => ?_⟩)
  · rintro ⟨-, same⟩
    exact (congrFun same W).mp (Set.eqOn_refl _ _)
  · refine ⟨(agree.mono (by simp)).trans mem, ?_⟩
    rw [stopping W₁ W (agree.mono (by simp))]
    exact funext fun _ => propext ⟨(·.trans agree), (·.trans agree.symm)⟩

theorem pr_reveal (reveal : Wiring a h → Finset (Socket a h))
    (stopping : ∀ W W', Agree (reveal W) W W' → reveal W' = reveal W) (E : Wiring a h → Prop) :
    (given K W₀).pr E = (given K W₀).ex fun W₁ => (given (K ∪ reveal W₁) W₁).pr E :=
  ex_reveal reveal stopping _

/-! ## The partner of one free port -/

variable {x : Socket a h}

/-- All free ports of one kind are equally likely partners. -/
theorem pr_mate_eq (closed : MateClosed W₀ K) {e e' : Socket a h} (mem : e ∈ ofKind a h (!x.2.isLeft) \ K)
    (mem' : e' ∈ ofKind a h (!x.2.isLeft) \ K) :
    ((given K W₀).pr fun W => W.mate x = e) = (given K W₀).pr fun W => W.mate x = e' := by
  rw [mem_sdiff, mem_ofKind] at mem mem'
  obtain ⟨Φ, exchange⟩ := exists_exchange (mem.1.trans mem'.1.symm)
  have fixes_known (z) (known : z ∈ K) : Equiv.swap e e' z = z :=
    Equiv.swap_apply_of_ne_of_ne (fun eq => mem.2 (eq ▸ known)) fun eq => mem'.2 (eq ▸ known)
  have fixes : Equiv.swap e e' x = x :=
    Equiv.swap_apply_of_ne_of_ne (fun eq => Bool.not_ne_self _ (eq ▸ mem.1).symm)
      fun eq => Bool.not_ne_self _ (eq ▸ mem'.1).symm
  rw [given, Law.pr_cond pr_agree_pos, Law.pr_cond pr_agree_pos]
  refine congrArg (· / _) ((pr_unif_equiv Φ _).symm.trans (Law.pr_congr _ fun W => and_congr ?_ ?_))
  · refine forall₂_congr fun z known => ?_
    rw [exchange, fixes_known z known, Equiv.swap_apply_eq_iff, fixes_known _ (closed known)]
  · rw [exchange, fixes, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

/-- The partner of a free port is uniform among the free ports of the opposite kind. -/
theorem card_mul_pr_mate_mem (closed : MateClosed W₀ K) (free : x ∉ K) (B : Finset (Socket a h)) :
    #(ofKind a h (!x.2.isLeft) \ K) * ((given K W₀).pr fun W => W.mate x ∈ B) =
      #(B ∩ (ofKind a h (!x.2.isLeft) \ K)) := by
  have mate_free (W : Wiring a h) (agree : Agree K W₀ W) : W.mate x ∈ ofKind a h (!x.2.isLeft) \ K :=
    mem_sdiff.2 ⟨mem_ofKind.2 (isLeft_mate W x), fun mem => free (mate_mate W x ▸ closed.congr agree.symm mem)⟩
  have count (B : Finset (Socket a h)) : ((given K W₀).pr fun W => W.mate x ∈ B) =
      #(B ∩ (ofKind a h (!x.2.isLeft) \ K)) * (given K W₀).pr fun W => W.mate x = W₀.mate x := by
    calc _ = ((given K W₀).map fun W => W.mate x).pr (· ∈ B ∩ (ofKind a h (!x.2.isLeft) \ K)) := by
          rw [Law.pr_map]
          exact Law.pr_congr_support _ fun W mem =>
            ⟨fun inB => mem_inter.2 ⟨inB, mate_free W (mem_support_given.1 mem)⟩, fun both => (mem_inter.1 both).1⟩
      _ = _ := by
          rw [Law.pr_mem, ← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun e mem => pr_mate_eq closed (mem_inter.1 mem).2 (mate_free W₀ (Set.eqOn_refl _ _))
  have total := count univ
  rw [Law.pr_eq_one _ fun _ => mem_univ _, univ_inter] at total
  rw [count B, mul_left_comm, ← total, mul_one]

/-- A free port has its partner among `b` given ports with probability at most `2 b / m`, provided that the number of
revealed ports is at most `b` or at most `m / 2`. -/
theorem pr_mate_mem_le (closed : MateClosed W₀ K) (free : x ∉ K) (B : Finset (Socket a h)) {b : ℕ} (small : #B ≤ b)
    (few : #K ≤ b ∨ 2 * #K ≤ h * a) : ((given K W₀).pr fun W => W.mate x ∈ B) ≤ 2 * b / (h * a : ℕ) := by
  have pos : 0 < h * a := card_ofKind (a := a) (h := h) x.2.isLeft ▸ card_pos.2 ⟨x, mem_ofKind.2 rfl⟩
  have nonneg := (given K W₀).pr_nonneg fun W => W.mate x ∈ B
  rw [le_div_iff₀ (Nat.cast_pos.2 pos)]
  by_cases half : 2 * #K ≤ h * a
  · have many := le_card_sdiff K (ofKind a h (!x.2.isLeft))
    rw [card_ofKind] at many
    have many : ((h * a : ℕ) : ℝ) ≤ 2 * #(ofKind a h (!x.2.isLeft) \ K) := by
      exact_mod_cast show h * a ≤ 2 * #(ofKind a h (!x.2.isLeft) \ K) by omega
    have hits : (#(B ∩ (ofKind a h (!x.2.isLeft) \ K)) : ℝ) ≤ b :=
      Nat.cast_le.2 ((card_le_card inter_subset_left).trans small)
    linarith [card_mul_pr_mate_mem closed free B, mul_le_mul_of_nonneg_left many nonneg]
  · exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (Law.pr_le_one _ _)).trans
      (by exact_mod_cast show h * a ≤ 2 * b by omega)

theorem le_pr_mate_mem (closed : MateClosed W₀ K) (free : x ∉ K) {Y : Finset (Socket a h)}
    (subset : Y ⊆ ofKind a h (!x.2.isLeft) \ K) : #Y / (h * a : ℕ) ≤ (given K W₀).pr fun W => W.mate x ∈ Y := by
  have pos : 0 < h * a := card_ofKind (a := a) (h := h) x.2.isLeft ▸ card_pos.2 ⟨x, mem_ofKind.2 rfl⟩
  have count := card_mul_pr_mate_mem closed free Y
  rw [inter_eq_left.2 subset] at count
  rw [div_le_iff₀' (Nat.cast_pos.2 pos), ← count]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_le_card sdiff_subset).trans (card_ofKind _).le))
    (Law.pr_nonneg _ _)

/-! ## Two sets of free ports -/

/-- Two large sets of free ports of opposite kinds are unlikely to have no wire between them. -/
theorem pr_no_wire_le {kind : Bool} {X Y : Finset (Socket a h)} (closed : MateClosed W₀ K)
    (freeX : X ⊆ ofKind a h kind \ K) (freeY : Y ⊆ ofKind a h (!kind) \ K) :
    ((given K W₀).pr fun W => ∀ x ∈ X, W.mate x ∉ Y) ≤ (1 - #Y / (h * a : ℕ)) ^ #X := by
  have nonneg : (0 : ℝ) ≤ 1 - #Y / (h * a : ℕ) :=
    sub_nonneg.2 (div_le_one_of_le₀ (Nat.cast_le.2 ((card_le_card (freeY.trans sdiff_subset)).trans (card_ofKind _).le))
      (Nat.cast_nonneg _))
  induction X using Finset.induction_on generalizing K W₀ with
  | empty => simp
  | insert x X new ih =>
    obtain ⟨x_kind, x_free⟩ := mem_sdiff.1 (freeX (mem_insert_self x X))
    obtain rfl := mem_ofKind.1 x_kind
    -- Reveal the partner of `x`. If it is not in `Y`, then all other ports are still free.
    have rest (W₁ : Wiring a h) (agree : Agree K W₀ W₁) :
        ((given (K ∪ {x, W₁.mate x}) W₁).pr fun W => ∀ z ∈ insert x X, W.mate z ∉ Y) ≤
          (if W₁.mate x ∉ Y then 1 else 0) * (1 - #Y / (h * a : ℕ)) ^ #X := by
      by_cases hit : W₁.mate x ∈ Y
      · rw [ite_eq_right (not_not.2 hit), zero_mul]
        refine (Law.pr_eq_zero_iff.2 fun W mem misses => misses x (mem_insert_self x X) ?_).le
        rwa [agree_of_mem_given mem (mem_insert_self x _)]
      rw [ite_eq_left hit, one_mul]
      refine (Law.pr_mono _ fun W misses z mem => misses z (mem_insert_of_mem mem)).trans
        (ih (closed.reveal agree (mateClosed_pair W₁ x)) (fun z mem => ?_) fun z mem => ?_)
      · obtain ⟨z_kind, z_free⟩ := mem_sdiff.1 (freeX (mem_insert_of_mem mem))
        have ne : z ≠ x := fun eq => new (eq ▸ mem)
        have ne' : z ≠ W₁.mate x := fun eq =>
          Bool.not_ne_self _ ((isLeft_mate W₁ x).symm.trans (eq ▸ mem_ofKind.1 z_kind))
        exact mem_sdiff.2 ⟨z_kind, by simp [z_free, ne, ne']⟩
      · obtain ⟨z_kind, z_free⟩ := mem_sdiff.1 (freeY mem)
        have ne : z ≠ x := fun eq => Bool.not_ne_self _ (eq ▸ mem_ofKind.1 z_kind).symm
        have ne' : z ≠ W₁.mate x := fun eq => hit (eq ▸ mem)
        exact mem_sdiff.2 ⟨z_kind, by simp [z_free, ne, ne']⟩
    rw [pr_reveal (fun W => {x, W.mate x}) fun W W' agree => by rw [agree (mem_insert_self x _)]]
    refine (Law.ex_mono_support _ fun W₁ mem => rest W₁ (mem_support_given.1 mem)).trans ?_
    rw [Law.ex_mul_const, ← Law.pr_eq, Law.pr_not, card_insert_of_notMem new, pow_succ']
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (le_pr_mate_mem closed x_free freeY) 1) (pow_nonneg nonneg _)

end RandomWiring.Exploration
