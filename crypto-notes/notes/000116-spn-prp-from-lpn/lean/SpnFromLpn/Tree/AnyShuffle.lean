import SpnFromLpn.Tree.Gates
import SpnFromLpn.Tree.Mixing

/-!
# A circuit that may shuffle the deck in any way (Lemma 8.2)

For any finite set of other wires there is a keyed circuit that writes only to the deck, and that for suitable keys shuffles
it by any given function of those wires. We use it with no other wires, and with two other decks.
-/

noncomputable section
namespace SpnFromLpn.Decks
open Complexity Cryptography Equiv

variable {U : Type}

/-- The four wires of the deck. -/
def deckWires : Fin 4 ↪ U ⊕ Fin 4 := .inr

theorem controlled_const (c : Shuffle) : controlled (A := U) (fun _ => c) = onWires deckWires c.val := by
  refine Equiv.ext fun x => funext fun w => ?_
  cases w with
  | inl u => rw [controlled_inl, onWires_of_ne fun _ => Sum.inr_ne_inl]
  | inr j => exact (onWires_apply deckWires c.val x j).symm

/-! ## A subgroup that traps the gates that write to the deck -/

section
variable {N : Subgroup (Perm (U ⊕ Fin 4 → F2))}
  (traps : ∀ g : KeyedGate (U ⊕ Fin 4), g.target.isRight → Traps N (law g.perm))
include traps

/-- It contains the cut by a wire `u`, which is one gate under two different keys. -/
theorem cut_mem_of_traps [DecidableEq U] {u : U ⊕ Fin 4} (valid : KeyedGate.Valid ⟨u, .inr 1, .inr 0⟩) (b : F2) :
    ∃ f ∈ N, ∀ x w, f x w = x w + if w = .inr 0 then x u + b else 0 := by
  refine ⟨_, (traps ⟨u, .inr 1, .inr 0⟩ rfl).coset _ (mem_support_law.2 ⟨(b, 0), rfl⟩) _ (mem_support_law.2 ⟨(b, 1), rfl⟩),
    fun x w => ?_⟩
  have hu : u ≠ .inr 0 := valid.2.1
  have cancel : ∀ a c d : F2, a + c * (d + 1) + c * d = a + c := by decide
  by_cases h : w = .inr 0 <;> simp [KeyedGate.perm_apply, valid, hu, h, cancel]

/-- It contains the plain cut, and every shuffle normalizes it. So by simplicity it contains every shuffle. -/
theorem shuffle_mem_of_traps (c : Shuffle) : controlled (fun _ => c) ∈ N := by
  classical
  have normalizes : alternatingGroup (Str 4) ≤ (Subgroup.normalizer N).comap (onWires (deckWires (U := U))) := by
    refine shuffles_le_of_gates fun g k => ?_
    have conj := (traps (g.map deckWires) rfl).conj _ (mem_support_law.2 ⟨k, rfl⟩)
    have self := inv_mul_cancel ((g.map (deckWires (U := U))).perm k)
    rw [Subgroup.mem_comap, ← KeyedGate.perm_map, Subgroup.mem_normalizer_iff]
    rw [KeyedGate.perm_inv] at conj self ⊢
    generalize (g.map (deckWires (U := U))).perm k = π at conj self
    refine fun f => ⟨conj f, fun h => ?_⟩
    have back := conj _ h
    rwa [← mul_assoc, ← mul_assoc, self, one_mul, mul_assoc, self, mul_one] at back
  have plain : controlled (fun _ => cutIf 1) ∈ N := by
    obtain ⟨f, hf, ef⟩ := cut_mem_of_traps traps (u := .inr 2) (by simp [KeyedGate.Valid]) 0
    obtain ⟨g, hg, eg⟩ := cut_mem_of_traps traps (u := .inr 2) (by simp [KeyedGate.Valid]) 1
    have cancel : ∀ a c : F2, a + (c + 1) + c = a + 1 := by decide
    have both : controlled (fun _ => cutIf 1) = f * g := Equiv.ext fun x => funext fun w => by
      cases w with
      | inl u => simp [ef, eg]
      | inr j => rw [controlled_inr, cutIf_apply]; by_cases h : j = 0 <;> simp [ef, eg, h, cancel]
    rw [both]
    exact N.mul_mem hf hg
  rw [controlled_const, ← Subgroup.mem_comap] at plain ⊢
  refine Perm.alternatingGroup_le_of_conj_mem (N := N.comap (onWires deckWires)) (fun σ hσ τ hτ => ?_)
    (by rw [card_deck]; omega) (fun trivial => ?_) c.2
  · rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact (Subgroup.mem_normalizer_iff.1 (Subgroup.mem_comap.1 (normalizes hτ)) _).1 (Subgroup.mem_comap.1 hσ)
  · rw [trivial, Subgroup.mem_bot, cutIf_one] at plain
    exact cut_ne_one (Subtype.ext plain)

/-- It contains every controlled shuffle, since the cut by a suitable wire tells any two addresses apart. -/
theorem controlled_mem_of_traps [Finite U] (γ : (U → F2) → Shuffle) : controlled γ ∈ N := by
  classical
  have := Fintype.ofFinite U
  have constant (c : Shuffle) : (fun _ => c) ∈ N.comap controlled := Subgroup.mem_comap.2 (shuffle_mem_of_traps traps c)
  suffices h : N.comap controlled = ⊤ by rw [← Subgroup.mem_comap, h]; exact Subgroup.mem_top γ
  refine eq_top_of_separates
    (fun c γ hγ => (N.comap controlled).mul_mem ((N.comap controlled).mul_mem (constant c) hγ) (constant c⁻¹))
    (fun _ => ⟨fun _ => cut, constant cut, cut_ne_one⟩) fun a b ne => ?_
  obtain ⟨u, hu⟩ := Function.ne_iff.1 ne
  obtain ⟨f, hf, e⟩ := cut_mem_of_traps traps (u := .inl u) (by simp [KeyedGate.Valid]) (b u)
  have cuts : controlled (fun x => cutIf (x u + b u)) = f :=
    Equiv.ext fun x => funext fun w => by cases w <;> simp [e, cutIf_apply]
  refine ⟨fun x => cutIf (x u + b u), by rwa [Subgroup.mem_comap, cuts], ?_, by simp [CharTwo.add_self_eq_zero]⟩
  simpa only [F2.add_eq_one_iff.2 hu, cutIf_one] using cut_ne_one

end

/-! ## The circuit -/

/-- The circuit writes only to the deck, and shuffles it by a function that is drawn from `μ` and may be any function. -/
structure ShufflesAnyhow (c : KeyedCircuit (U ⊕ Fin 4)) (μ : Law ((U → F2) → Shuffle)) : Prop where
  writes : ∀ g ∈ c, g.target.isRight
  run_eq : run c = μ.map controlled
  all : ∀ γ, γ ∈ μ.support

variable (U) [Finite U]

/-- **Lemma 8.2.** -/
theorem exists_shufflesAnyhow : ∃ (c : KeyedCircuit (U ⊕ Fin 4)) (μ : Law _), ShufflesAnyhow c μ := by
  obtain ⟨N, traps, _, ⟨c, writes, rfl⟩, all⟩ := exists_trap
    { carrier := {μ | ∃ c : KeyedCircuit (U ⊕ Fin 4), (∀ g ∈ c, g.target.isRight) ∧ run c = μ}
      one_mem' := ⟨[], by simp, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
        exact ⟨d ++ c, fun g hg => (List.mem_append.1 hg).elim (hd g) (hc g), run_append d c⟩ }
  have mem := controlled_mem_of_traps fun g hg => traps _ ⟨[g], by simpa using hg, run_singleton g⟩
  have injective : Function.Injective (controlled (A := U)) := fun γ δ e => funext fun a =>
    Subtype.ext (Equiv.ext fun y => funext fun j => congrArg (fun f : Perm (_ → F2) => f (Sum.elim a y) (.inr j)) e)
  have values := run_mem_valuesIn (H := (controlled (A := U)).range.toSubmonoid) fun g hg k =>
    MonoidHom.mem_range.2 (perm_mem_controlled (writes g hg) k)
  refine ⟨c, (run c).map (Function.invFun controlled), writes, ?_, fun γ => ?_⟩
  · rw [Law.map_map, Law.map_congr_support _ fun f hf => Function.invFun_eq (MonoidHom.mem_range.1 (values f hf)),
      Law.map_id]
  · exact Law.mem_support_map.2 ⟨_, all _ (mem γ), Function.leftInverse_invFun injective γ⟩

/-- The circuit `Σ`, whose size depends only on the number of wires. -/
def anyShuffle : KeyedCircuit (U ⊕ Fin 4) := (exists_shufflesAnyhow U).choose

/-- The function by which `Σ` shuffles the deck. -/
def anyFunction : Law ((U → F2) → Shuffle) := (exists_shufflesAnyhow U).choose_spec.choose

theorem anyShuffle_spec : ShufflesAnyhow (anyShuffle U) (anyFunction U) := (exists_shufflesAnyhow U).choose_spec.choose_spec

theorem anyShuffle_ne_nil : anyShuffle U ≠ [] := fun nil => by
  have h : controlled (fun _ => cutIf 1) ∈ ((anyFunction U).map controlled).support :=
    Law.mem_support_map.2 ⟨_, (anyShuffle_spec U).all _, rfl⟩
  rw [← (anyShuffle_spec U).run_eq, nil, run_nil, mem_support_one] at h
  exact absurd ((cutIf_apply 1 0 0).symm.trans (congrArg (fun f : Perm (U ⊕ Fin 4 → F2) => f 0 (.inr 0)) h))
    (show ¬_ = (0 : F2) by decide)

end SpnFromLpn.Decks
