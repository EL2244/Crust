import ConstantNoise.Simulation.Chains
import ConstantNoise.Simulation.Messages

/-! # Giving Tag and Slow chosen values, by changing the ends of chains -/

noncomputable section
namespace ConstantNoise
open Function
variable {I β : Type} [Finite I] [Format β] {μ : Law Hash} {B : ℕ} {H H' : Hash} {S : Use → Prop}

/-- The input has the form of the last step of a chain with the number `i`. -/
def ChainInput.IsLast (x : ChainInput) (i : Fin 9) : Prop := ∃ ξ last, x = Chain.input (ξ, i) (lastStep i) last

/-- Changing ends does not move the inputs that give the ends. -/
theorem Hash.DiffersOnly.lastInput (h : H'.DiffersOnly H S) (ends : ∀ x, S (.chain x) → ∃ i, x.IsLast i) (ξ : Str 704)
    (i : Fin 9) : H'.stepInput (ξ, i) (lastStep i) = H.stepInput (ξ, i) (lastStep i) :=
  congrArg (Chain.input (ξ, i) _) <| h.chainBlock (ξ, i) fun j lt mem => by
    obtain ⟨i', ξ', last, e⟩ := ends _ mem
    obtain ⟨same, rfl⟩ := Chain.input_inj (lt.trans (lastStep_lt i)) (lastStep_lt i') e
    rw [(Prod.mk.inj same).2] at lt
    exact lt_irrefl _ lt

/-- Let chain `i` of each string `ξ t` have an end that begins with `v t`. -/
def Hash.withEnds (H : Hash) (ξ : I → Str 704) (i : Fin 9) (v : I → β) : Hash :=
  H.program (fun t => .chain (H.stepInput (ξ t, i) (lastStep i))) v

/-- The end of chain 0 makes up for the other seven summands. -/
def Hash.withSlows (H : Hash) (ξ : I → Str 704) (s : I → SlowParts) : Hash :=
  H.withEnds ξ 0 fun t => reread (s t) - ∑ i : Fin 7, chainEnd H (ξ t) i.succ.castSucc

variable (ξ : I → Str 704) (i : Fin 9) (v : I → β)

theorem withEnds_differs (H : Hash) (short : bitLength β ≤ 1088) :
    (H.withEnds ξ i v).DiffersOnly H fun u => ∃ x : ChainInput, u = .chain x ∧ x.IsLast i :=
  .program .refl (fun t => ⟨_, rfl, ξ t, _, rfl⟩) fun _ _ _ => short

theorem Hash.DiffersOnly.withEnds (h : H'.DiffersOnly H S) (short : bitLength β ≤ 1088)
    (ends : ∀ x, S (.chain x) → ∃ i, x.IsLast i) (mem : ∀ t, S (.chain (H.stepInput (ξ t, i) (lastStep i)))) :
    (H'.withEnds ξ i v).DiffersOnly H S :=
  h.program (fun t => by rw [h.lastInput ends]; exact mem t) fun _ _ _ => short

theorem chainEnd_withEnds (H : Hash) (short : bitLength β ≤ 1088) (ξ' : Str 704) {i' : Fin 9} (ne : i' ≠ i) :
    chainEnd (H.withEnds ξ i v) ξ' i' = chainEnd H ξ' i' := by
  refine (withEnds_differs ξ i v H short).chainEnd ?_
  rintro x ⟨_, e, ξ, last, rfl⟩
  rw [Use.chain.inj e, Chain.chain_input (lastStep_lt i)]
  exact fun same => ne (Prod.mk.inj same).2.symm

theorem slowParts_withTags (H : Hash) (τ : I → Str 384) (ξ' : Str 704) : slowParts (H.withEnds ξ 8 τ) ξ' = slowParts H ξ' := by
  simp only [slowParts, slow, chainEnd_withEnds ξ 8 τ H (by simp) ξ' (castSucc_ne_eight _)]

theorem succ_castSucc_ne_zero : ∀ i : Fin 7, i.succ.castSucc ≠ (0 : Fin 9) := by decide

variable [LawfulFormat β] {ξ}

theorem get_withEnds (H : Hash) (short : bitLength β ≤ 1088) (inj : Injective ξ) (t : I) :
    (H.withEnds ξ i v).get (.chain ((H.withEnds ξ i v).stepInput (ξ t, i) (lastStep i))) = v t := by
  rw [(withEnds_differs ξ i v H short).lastInput fun x ⟨y, e, last⟩ => ⟨i, Use.chain.inj e ▸ last⟩]
  exact H.get_program (u := fun t => .chain (H.stepInput (ξ t, i) (lastStep i)))
    (fun t t' e => inj (congrArg Prod.fst (Use.chain.inj e))) v t

theorem tag_withTags (H : Hash) (inj : Injective ξ) (τ : I → Str 384) (t : I) : tag (H.withEnds ξ 8 τ) (ξ t) = τ t := by
  rw [tag_eq, get_withEnds 8 τ H (by simp) inj]

theorem slowParts_withSlows (H : Hash) (inj : Injective ξ) (s : I → SlowParts) (t : I) :
    slowParts (H.withSlows ξ s) (ξ t) = s t := by
  rw [slowParts, slow, Fin.sum_univ_succ, Hash.withSlows, Fin.castSucc_zero, chainEnd_eq, get_withEnds 0 _ H (by simp) inj]
  simp only [chainEnd_withEnds (β := Str 1088) ξ 0 _ H (by simp) _ (succ_castSucc_ne_zero _)]
  rw [sub_add_cancel, reread_reread (by simp)]

variable (ξ) [Finite β] [Nonempty β]

/-- Uniform ends leave the oracle uniform. -/
theorem IsRandom.withEnds (random : IsRandom μ B) (short : bitLength β ≤ 1088) :
    Keeps μ fun (v : I → β) H => H.withEnds ξ i v :=
  Keeps.adaptive (T := fun (x : I → {x : ChainInput // x.IsLast i}) (v : I → β) (H : Hash) => H.program (fun t => .chain (x t)) v)
    (fun _ => random.program (random.fits (by omega)) _) (fun H t => ⟨H.stepInput (ξ t, i) (lastStep i), _, _, rfl⟩)
    fun x v H => funext fun t => Subtype.ext <| Hash.DiffersOnly.lastInput (S := fun u => ∃ t, u = .chain (x t))
      (.program .refl (fun t => ⟨t, rfl⟩) fun _ _ _ => short) (fun _ ⟨t, e⟩ => ⟨i, Use.chain.inj e ▸ (x t).2⟩) _ _

/-- So do uniform values of Slow. -/
theorem IsRandom.withSlows (random : IsRandom μ B) : Keeps μ fun (s : I → SlowParts) H => H.withSlows ξ s := by
  refine Keeps.adaptive
    (T := fun (rest : I → Str 1088) (s : I → SlowParts) (H : Hash) => H.withEnds ξ 0 fun t => reread (s t) - rest t)
    (fun rest => (random.withEnds (β := Str 1088) ξ 0 (by simp)).reindex ?_)
    (fun H t => ∑ i : Fin 7, chainEnd H (ξ t) i.succ.castSucc) fun rest s H => ?_
  · rw [← law_add_right (-rest), ← law_comp (law_entries I (law_reread (α := SlowParts) (β := Str 1088) (by simp)))]
    exact law_congr fun s => funext fun t => sub_eq_add_neg _ _
  · simp only [chainEnd_withEnds (β := Str 1088) ξ 0 _ H (by simp) _ (succ_castSucc_ne_zero _)]

end ConstantNoise
