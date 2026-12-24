import MinRankToLPN.Merging.Colourings
import MinRankToLPN.Merging.Dealing

/-!
# Expanding the products (Section 11.6)

One generation trades its cross terms for products (`Deals.colour`) and merges each class of these into one product (`merge_class`).
What is left over is the cross terms of the next generation. Those of the last generation are tiny, and become unknowns.
-/

noncomputable section
namespace MinRankToLPN.Merging
open Finset Generation

variable {R B S Own Bit Idx ι : Type} [CommRing R] [Fintype ι] [Fintype Idx] {g r s n nodes G size thin : ℕ} {p : Pads R g r B S}

/-- Few bits can be written in a short index. -/
theorem exists_column [Fintype B] {C : Finset Bit} (small : #C ≤ size) (fits : 2 ^ size ≤ Fintype.card B) :
    ∃ a : (Bit → Bool) → B, ∀ ω ω', a ω = a ω' ↔ ∀ b ∈ C, ω b = ω' b := by
  classical
  obtain ⟨e⟩ : Nonempty ((C → Bool) ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (Nat.pow_le_pow_right two_pos small).trans fits)
  exact ⟨fun ω => e fun b => ω b, fun ω ω' => by simp [funext_iff]⟩

namespace Pads

/-- Sums of cross terms, of which the `P`-th reads only the bits `C P`. -/
def crossTerms (p : Pads R g r B S) (s : ℕ) (C : ι → Set Bit) : AddSubmonoid ((Bit → Bool) → R) where
  carrier := {v | ∃ x : ι → (Bit → Bool) → R, (∀ P ω, x P ω ∈ p.forms s) ∧ (∀ P, DependsOn (x P) (C P)) ∧ ∀ ω, v ω = ∑ P, x P ω}
  zero_mem' := ⟨fun _ _ => 0, fun _ _ => zero_mem _, fun _ _ _ _ => rfl, by simp⟩
  add_mem' := fun ⟨x, mem, reads, eq⟩ ⟨x', mem', reads', eq'⟩ =>
    ⟨fun P ω => x P ω + x' P ω, fun P ω => add_mem (mem P ω) (mem' P ω),
      fun P ω ω' h => congrArg₂ _ (reads P h) (reads' P h), by simp [eq, eq', sum_add_distrib]⟩

theorem mem_crossTerms {C : ι → Set Bit} {v : (Bit → Bool) → R} (P : ι) (mem : ∀ ω, v ω ∈ p.forms s) (reads : DependsOn v (C P)) :
    v ∈ p.crossTerms s C := by
  classical
  refine ⟨fun Q ω => if Q = P then v ω else 0, fun Q ω => ?_, fun Q ω ω' h => ?_, by simp⟩ <;> dsimp only <;> split_ifs with eq
  exacts [mem ω, zero_mem _, reads (eq ▸ h), rfl]

/-- Merging the class of height `k`, together with the constants, leaves only cross terms of the next generation. -/
theorem merge_class [NeZero g] [Nontrivial Idx] {Γ : Generation} {C : (Γ.next g Idx).Node → Set Bit}
    (φ : Γ.Node × Idx → Fin g → (Bit → Bool) → R) (mem : ∀ β u ω, φ β u ω ∈ p.factors s u)
    (reads : ∀ w u, DependsOn (φ (parent w u) u) (C w)) (k : ℕ) :
    (fun ω => ∏ u, (p.const u + ∑ β, if Γ.height β.1 = k then φ β u ω else 0) - ∏ u, p.const u -
      ∑ β, if Γ.height β.1 = k then ∏ u, φ β u ω else 0) ∈ p.crossTerms s C := by
  classical
  let f (ω) (o : Option (Γ.Node × Idx)) (u : Fin g) : R := o.elim (p.const u) fun β => if Γ.height β.1 = k then φ β u ω else 0
  have each (w : Fin g → Option (Γ.Node × Idx)) : (fun ω => if Constant w then 0 else ∏ u, f ω (w u) u) ∈ p.crossTerms s C := by
    by_cases mixed : Constant w
    · simp only [ite_eq_left mixed]
      exact zero_mem _
    simp only [ite_eq_right mixed]
    by_cases outside : ∃ u β, w u = some β ∧ Γ.height β.1 ≠ k
    · obtain ⟨u, β, eq, ne⟩ := outside
      rw [funext fun ω => prod_eq_zero (f := fun u => f ω (w u) u) (mem_univ u) (by simp [f, eq, ne])]
      exact zero_mem _
    -- A constant reads nothing, so we may count it as a factor of some other product of the class.
    have inside {u β} (eq : w u = some β) : Γ.height β.1 = k := by_contra fun ne => outside ⟨u, β, eq, ne⟩
    obtain ⟨u₀, ne⟩ := not_forall.1 (not_exists.1 mixed none)
    obtain ⟨β₀, first⟩ := Option.ne_none_iff_exists'.1 ne
    obtain ⟨i, other⟩ := exists_ne β₀.2
    have height (u) : Γ.height ((w u).getD (β₀.1, i)).1 = k := by
      rcases eq : w u with _ | β
      exacts [(inside first :), inside eq]
    let child : (Γ.next g Idx).Node := ⟨fun u => (w u).getD (β₀.1, i), fun ⟨a, all⟩ => mixed ⟨some β₀, fun u => by
      have same := (all u).trans (all u₀).symm
      rcases eq : w u with _ | β <;> simp only [eq, first, Option.getD] at same
      exacts [(other (congrArg Prod.snd same)).elim, congrArg some same]⟩, fun u v => (height u).trans (height v).symm⟩
    refine mem_crossTerms child (fun ω => p.prod_mem fun u => ?_) fun ω ω' h => prod_congr rfl fun u _ => ?_
    · rcases w u with _ | β
      · exact .inl rfl
      · simp only [f, Option.elim]
        split_ifs
        exacts [.inr (mem β u ω), .inr (zero_mem _)]
    · have same : φ ((w u).getD (β₀.1, i)) u ω = φ ((w u).getD (β₀.1, i)) u ω' := reads child u h
      revert same
      rcases w u with _ | β <;> simp +contextual [f]
  refine Eq.subst (motive := (· ∈ p.crossTerms s C)) (funext fun ω => ?_) (sum_mem (t := univ) fun w _ => each w)
  have expand := prod_sum_eq (f ω)
  have diagonal (β) : ∏ u, f ω (some β) u = if Γ.height β.1 = k then ∏ u, φ β u ω else 0 := by
    split_ifs with h <;> simp [f, h, NeZero.ne g]
  simp only [Fintype.sum_option, diagonal] at expand
  rw [Finset.sum_apply, sub_sub]
  exact eq_sub_of_add_eq' expand.symm

variable [Fintype B] [Fintype S] [Fintype Own] [Fintype Bit]

/-- Cross terms can be traded for products that deal out their own bits by any prescribed colourings. -/
theorem Deals.colour (deals : p.Deals (Bit → Bool) Own Idx n (2 ^ Fintype.card Bit) nodes) (few : Fintype.card ι ≤ nodes)
    (fits : 2 ^ size ≤ Fintype.card Own) (fits' : 2 ^ thin ≤ Fintype.card B) (waiting : Set Bit) {own : ι → Finset Bit}
    (small : ∀ P, #(own P) ≤ size) (colour : ι × Idx → Bit → Fin g) (narrow : ∀ β u, #{b ∈ own β.1 | colour β b = u} ≤ thin)
    {C : ι → Set Bit} (sub : ∀ P, ∀ b ∈ C P, b ∈ waiting ∨ b ∈ own P) {v : (Bit → Bool) → R}
    (hv : v ∈ p.crossTerms s C) :
    ∃ φ : ι × Idx → Fin g → (Bit → Bool) → R, (∀ β u ω, φ β u ω ∈ p.factors (s + n) u) ∧
      (∀ β u, DependsOn (φ β u) {b | b ∈ waiting ∨ b ∈ own β.1 ∧ colour β b = u}) ∧
      p.Adds s (s + n) fun ω => ∑ β, ∏ u, φ β u ω - v ω := by
  classical
  obtain ⟨x, mem, reads, eq⟩ := hv
  choose a same using fun P => exists_column (small P) fits
  choose column same' using fun β u => exists_column (narrow β u) fits'
  obtain ⟨φ, φ_mem, φ_reads, adds⟩ := deals s ι (Bit → Bool) few (by simp) (fun _ ω b => if b ∈ waiting then ω b else false) a
    (fun P β => column (P, β)) x
    (fun P β ω ω' => by
      simp only [same, same', mem_filter]
      exact ⟨fun h u b hb => h b hb.1, fun h b hb => h _ b ⟨hb, rfl⟩⟩) mem
    (fun P ω ω' core own => reads P fun b hb => (sub P b hb).elim (fun h => by simpa [h] using congrFun core b)
      ((same P ω ω').1 own b))
  refine ⟨fun β => φ β.1 β.2, fun β => φ_mem _ _, fun β u ω ω' h => ?_,
    adds.congr rfl fun ω => by rw [sum_sub_distrib, eq, Fintype.sum_prod_type]⟩
  exact φ_reads _ _ u ω ω' (funext fun b => ite_congr rfl (fun hb => h b (.inl hb)) fun _ => rfl)
    ((same' _ _ _ _).2 fun b hb => h b (.inr (mem_filter.1 hb)))

variable [NeZero g] [Nontrivial Idx]

/-- One generation leaves one product for each height. -/
theorem one_generation (layout : Layout g Idx Bit G size thin) (deals : p.Deals (Bit → Bool) Own Idx n (2 ^ Fintype.card Bit) nodes)
    (fits : 2 ^ size ≤ Fintype.card Own) (fits' : 2 ^ thin ≤ Fintype.card B) {j : ℕ} (lt : j < G) (few : Fintype.card (generation g Idx j).Node ≤ nodes)
    {v : (Bit → Bool) → R} (hv : v ∈ p.crossTerms s fun P => {b | P ∈ (layout.history b).readers j}) :
    ∃ ψ : Fin G → Fin g → (Bit → Bool) → R, (∀ h u ω, ψ h u ω ∈ p.factors (s + n) u) ∧
      ∃ v' ∈ p.crossTerms (s + n) fun P => {b | P ∈ (layout.history b).readers (j + 1)},
        p.Adds s (s + n) fun ω => ∑ h, (∏ u, (p.const u + ψ h u ω) - ∏ u, p.const u) + v' ω - v ω := by
  choose own small mem_own using layout.small j lt.le
  choose part narrow mem_part using layout.narrow j lt
  have passed (b) := (layout.possible b).2 j lt
  obtain ⟨φ, mem, reads, adds⟩ := deals.colour few fits fits' {b | j < layout.block b} small
    (fun β b => (layout.history b).colour j β)
    (fun β u => (card_le_card fun b hb => mem_part β u b ((mem_own _ b).1 (mem_filter.1 hb).1).1
      ((mem_own _ b).1 (mem_filter.1 hb).1).2 (mem_filter.1 hb).2).trans (narrow β u))
    (fun P b hb => (Nat.lt_or_ge j _).imp_right fun le => (mem_own P b).2 ⟨le, hb⟩) hv
  obtain ⟨x, x_mem, x_reads, eq⟩ := sum_mem (t := univ) fun (k : Fin G) _ =>
    merge_class (p := p) (C := fun P => {b | P ∈ (layout.history b).readers (j + 1)}) φ mem (fun w u ω ω' h => reads _ u fun b hb =>
      h b (hb.elim (fun waits => (layout.possible b).1 (j + 1) waits w)
        fun dealt => passed b ⟨u, ((mem_own _ b).1 dealt.1).2, dealt.2⟩)) k
  refine ⟨fun k u ω => ∑ β, if (generation g Idx j).height β.1 = k then φ β u ω else 0, fun k u ω => sum_mem fun β _ => ?_,
    fun ω => -∑ P, x P ω, ⟨fun P ω => -x P ω, fun P ω => neg_mem (x_mem P ω),
      fun P ω ω' h => congrArg _ (x_reads P h), fun ω => (sum_neg_distrib _).symm⟩, adds.congr rfl fun ω => ?_⟩
  · split_ifs
    exacts [mem β u ω, zero_mem _]
  have classes : ∑ k : Fin G, ∑ β, (if (generation g Idx j).height β.1 = k then ∏ u, φ β u ω else 0) = ∑ β, ∏ u, φ β u ω :=
    sum_comm.trans <| sum_congr rfl fun β _ => (Fintype.sum_eq_single ⟨_, (height_le β.1).trans_lt lt⟩
      fun k ne => ite_eq_right fun h => ne (Fin.ext h.symm)).trans (ite_eq_left rfl)
  simp only [← eq, Finset.sum_apply, sum_sub_distrib, classes]
  abel

/-- After the first pad, `pads` pads in all turn any noise that depends only on the first into `H` products. -/
def Merges (p : Pads R g r B S) (Pos : Type) (pads H : ℕ) : Prop :=
  ∀ v : Pos → R, (∀ ω, v ω ∈ p.forms 1) → ∃ ψ : Fin H → Fin g → Pos → R, (∀ h u ω, ψ h u ω ∈ p.factors pads u) ∧
    p.Adds 1 pads fun ω => ∑ h, ∏ u, (p.const u + ψ h u ω) - v ω

/-- `G` generations leave `G²` products. -/
theorem merges_of_layout (layout : Layout g Idx Bit G size thin)
    (deals : p.Deals (Bit → Bool) Own Idx n (2 ^ Fintype.card Bit) nodes) (fits : 2 ^ size ≤ Fintype.card Own)
    (fits' : 2 ^ thin ≤ Fintype.card B) (few : ∀ j ≤ G, Fintype.card (generation g Idx j).Node ≤ nodes)
    (leaves : nodes * Fintype.card Own ≤ Fintype.card B ^ g) :
    p.Merges (Bit → Bool) (1 + n * G + 1) (G * G) := by
  intro v hv
  have upTo : ∀ j ≤ G, ∃ ψ : Fin (G * j) → Fin g → (Bit → Bool) → R, (∀ h u ω, ψ h u ω ∈ p.factors (1 + n * j) u) ∧
      ∃ v' ∈ p.crossTerms (1 + n * j) fun P => {b | P ∈ (layout.history b).readers j}, p.Adds 1 (1 + n * j) fun ω =>
        ∑ h, (∏ u, (p.const u + ψ h u ω) - ∏ u, p.const u) + v' ω - (v ω - (G * G) • ∏ u, p.const u) := by
    intro j le
    induction j with
    | zero =>
      refine ⟨fun _ _ _ => 0, fun _ _ _ => zero_mem _, fun ω => v ω - (G * G) • ∏ u, p.const u, ?_, Adds.zero.congr rfl (by simp)⟩
      refine mem_crossTerms (ι := (generation g Idx 0).Node) ()
        (fun ω => sub_mem (hv ω) (nsmul_mem (p.prod_mem fun _ => .inl rfl) _)) fun ω ω' h => ?_
      rw [funext fun b => h b ((layout.possible b).1 0 (Nat.zero_le _) _)]
    | succ j ih =>
      obtain ⟨ψ, mem, v', hv', before⟩ := ih (by omega)
      obtain ⟨ψ', mem', v'', hv'', now⟩ := one_generation layout deals fits fits' le (few j (by omega)) hv'
      rw [Nat.mul_succ G j, Nat.mul_succ n j, ← add_assoc]
      refine ⟨Fin.append ψ ψ', fun h u ω => ?_, v'', hv'', (before.trans now).congr rfl fun ω => ?_⟩
      · induction h using Fin.addCases with
        | left h => simpa using p.factors_mono (Nat.le_add_right _ n) (mem h u ω)
        | right h => simpa using mem' h u ω
      · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
        abel
  obtain ⟨ψ, mem, v', ⟨x, x_mem, reads, eq⟩, before⟩ := upTo G le_rfl
  choose own small mem_own using layout.small G le_rfl
  choose a same using fun P => exists_column (small P) fits
  obtain ⟨name⟩ : Nonempty ((generation g Idx G).Node × Own ↪ (Fin g → B)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (Nat.mul_le_mul_right _ (few G le_rfl)).trans leaves)
  have last := encrypt_tiny x_mem (fun P ω => name (P, a P ω)) fun P P' ω ω' h => by
    obtain ⟨rfl, column⟩ := Prod.mk.inj (name.injective h)
    exact reads P fun b hb => (same P ω ω').1 column b ((mem_own P b).2 ⟨(layout.block b).2.le, hb⟩)
  refine ⟨ψ, fun h u ω => p.factors_mono (Nat.le_succ _) (mem h u ω), (before.trans last).congr rfl fun ω => ?_⟩
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, eq]
  abel

end Pads
end MinRankToLPN.Merging
