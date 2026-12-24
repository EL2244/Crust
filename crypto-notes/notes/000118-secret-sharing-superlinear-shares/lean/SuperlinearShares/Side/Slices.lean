import Shared.Probability.Coupling
import SuperlinearShares.Basic.Schemes
import SuperlinearShares.Selectors.Embedding

/-!
# Why the gain is small

Proposition 11.1. At each position `r`, a random bit `ρ_r` is shared among `Y` by a scheme for a slice. The selectors
that name `r` learn `S ⊕ ρ_r` and nothing else.
-/

noncomputable section

namespace SuperlinearShares

open Finset Party

variable {P V : Type} {m N : ℕ}

/-- The `k`-slice whose table is `f`. -/
def slice {k : ℕ} (pos : 0 < k) (f : Finset P → Bool) : AccessStructure P where
  Authorized Z := k < #Z ∨ #Z = k ∧ f Z
  mono A B sub h := by
    rcases sub.eq_or_ssubset with rfl | more
    exacts [h, .inl (by have := card_lt_card more; omega)]
  not_empty := by simp [pos.ne]

/-- To an unauthorized set, nothing changes if the secret is flipped. -/
theorem Scheme.Realizes.ex_eq_of_flip {σ : Scheme P Bool} {Γ : AccessStructure P} (h : σ.Realizes Γ 0 0) {A : Finset P}
    (hA : ¬Γ.Authorized A) {F G : σ.Ω → ℝ}
    (flip : ∀ ω ω', σ.secret ω = (!σ.secret ω') → σ.view A ω = σ.view A ω' → F ω = G ω') : σ.law.ex F = σ.law.ex G := by
  have independent := Law.mutualInfo_eq_zero_iff.1 (((perfect_iff_no_errors P Γ σ).1 h).2.privacy A hA)
  have same : (σ.law.map fun ω => (σ.secret ω, σ.view A ω)) = σ.law.map fun ω => (!σ.secret ω, σ.view A ω) := by
    show _ = (σ.law.map fun ω => (σ.secret ω, σ.view A ω)).map fun x => (!x.1, x.2)
    rw [independent, h.uniform]
    ext φ
    simp [Law.ex_prod, ex_unif_bool, add_comm]
  obtain ⟨π, ⟨left, right⟩, agree⟩ := Law.exists_coupling_of_map_eq same
  calc _ = (π.map Prod.fst).ex F := by rw [left]
    _ = (π.map Prod.snd).ex G := π.ex_congr_support fun ω hω => (Prod.mk.inj (agree ω hω)).elim (flip _ _)
    _ = _ := by rw [right]

/-- The shares, given the bits `masked r = S ⊕ ρ_r`, the shares `x` of `Y`, and the pads `ρ'`. -/
def selectorShare (masked : Fin m → ZMod 2) (x : Fin N → V) (pads : Fin m → Fin m → ZMod 2) :
    Party m N → (Fin m → ZMod 2) ⊕ V
  | .inl a => .inl fun b => masked (a + b) + ∑ b' ∈ univ.erase b, pads b b'
  | .inr (.inl b') => .inl fun b => pads b b'
  | .inr (.inr j) => .inr (x j)

variable {a b : Fin m} {Z : Finset (Fin N)} {masked masked' : Fin m → ZMod 2} {x x' : Fin N → V}

/-- The selectors learn the masked bit at the position that they name. -/
theorem selectorShare_determines {pads pads' : Fin m → Fin m → ZMod 2}
    (same : ∀ v ∈ coalition a b Z, selectorShare masked x pads v = selectorShare masked' x' pads' v) :
    masked (a + b) = masked' (a + b) ∧ ∀ j ∈ Z, x j = x' j := by
  have hq : ∑ b' ∈ univ.erase b, pads b b' = ∑ b' ∈ univ.erase b, pads' b b' := sum_congr rfl fun b' hb' =>
    congrFun (Sum.inl.inj (same (q b') (by simpa using hb'))) b
  have hp := congrFun (Sum.inl.inj (same (p a) (by simp))) b
  exact ⟨add_right_cancel (hq ▸ hp), fun j hj => Sum.inr.inj (same (y j) (by simpa using hj))⟩

/-- They learn nothing about the other masked bits, each of which is covered by a pad of the missing `q_b`. -/
theorem selectorShare_hides (named : masked (a + b) = masked' (a + b)) (same : ∀ j ∈ Z, x j = x' j) :
    ((law (selectorShare masked x)).map fun s (v : coalition a b Z) => s v) =
      (law (selectorShare masked' x')).map fun s (v : coalition a b Z) => s v := by
  refine view_eq_of_shift (fun c b' => if b' = b then masked' (a + c) - masked (a + c) else 0) fun pads => ?_
  rintro (a' | b' | j) hv
  · obtain rfl := p_mem_coalition.1 hv
    refine congrArg Sum.inl (funext fun c => ?_)
    simp only [Pi.add_apply, sum_add_distrib, sum_ite_eq', mem_erase, mem_univ, and_true]
    split_ifs with other
    · ring
    · rw [← not_not.1 other, named, add_zero]
  · simp [selectorShare, q_mem_coalition.1 hv]
  · exact congrArg Sum.inr (same j (y_mem_coalition.1 hv))

/-- **Proposition 11.1.** -/
theorem slices_suffice : SlicesSuffice := by
  classical
  intro m d size pos one cheap f
  choose σ realizes short using fun r : Fin m => cheap (r + d) (slice (Nat.add_pos_right r pos) f) fun A =>
    ⟨fun small h => by rcases h with h | h <;> omega, .inl⟩
  let shares (s : Bool) (ω : ∀ r, (σ r).Ω) :=
    selectorShare (fun r => bit s + bit ((σ r).secret (ω r))) fun j r => (σ r).share j (ω r)
  let deal (s : Bool) := (Law.pi fun r => (σ r).law).bind fun ω => law (shares s ω)
  have dealt {s x} (hx : x ∈ (deal s).support) : ∃ ω, (∀ r, ω r ∈ (σ r).law.support) ∧ ∃ pads, shares s ω pads = x := by
    simpa only [deal, Law.mem_support_bind, Law.mem_support_pi, mem_support_law] using hx
  refine ⟨.ofDealer deal, Scheme.ofDealer_uniform deal, fun v => ?_, fun a b Z card => ?_⟩
  · -- A selector has `m` bits, and a party of `Y` has `m` shares of slices.
    have bits : log₂ #(univ.image (Sum.inl : (Fin m → ZMod 2) → _ ⊕ ∀ r, (σ r).Share)) ≤ m * size := by
      simpa [card_image_of_injective _ Sum.inl_injective, Real.logb_pow] using le_mul_of_one_le_right m.cast_nonneg one
    rcases v with a | b | j
    iterate 2
      refine (dealers_keep_sizes _ _ _ deal _ _ fun s x hx => ?_).trans bits
      obtain ⟨ω, -, pads, rfl⟩ := dealt hx
      exact mem_image_of_mem _ (mem_univ _)
    refine (dealers_keep_sizes _ _ _ deal _
      ((Fintype.piFinset fun r => ((σ r).law.map ((σ r).share j)).support).image .inr) fun s x hx => ?_).trans ?_
    · obtain ⟨ω, hω, pads, rfl⟩ := dealt hx
      exact mem_image_of_mem _ (Fintype.mem_piFinset.2 fun r => Law.mem_support_map.2 ⟨_, hω r, rfl⟩)
    · rw [card_image_of_injective _ Sum.inr_injective, Fintype.card_piFinset, Nat.cast_prod,
        Real.logb_prod _ _ fun r _ => Nat.cast_ne_zero.2 (Law.support_nonempty _).card_pos.ne']
      exact (sum_le_sum fun r _ => short r j).trans_eq (by simp)
  split_ifs with accepted
  · -- The coalition learns both `ρ_r` and `S ⊕ ρ_r`.
    refine Law.condEntropy_eq_zero_iff.2 ?_
    rintro ⟨s, x⟩ hx ⟨s', x'⟩ hx' same
    obtain ⟨ω, hω, pads, rfl⟩ := @dealt s x (Scheme.mem_support_ofDealer deal (ω := (s, x)) hx)
    obtain ⟨ω', hω', pads', rfl⟩ := @dealt s' x' (Scheme.mem_support_ofDealer deal (ω := (s', x')) hx')
    replace same : ∀ v ∈ coalition a b Z, shares s ω pads v = shares s' ω' pads' v := fun v hv => congrFun same ⟨v, hv⟩
    obtain ⟨masked, hy⟩ := selectorShare_determines same
    have mask := Law.condEntropy_eq_zero_iff.1
      (((perfect_iff_no_errors _ _ _).1 (realizes (a + b))).2.correctness Z (.inr ⟨card, accepted⟩)) _ (hω _) _ (hω' _)
      (funext fun j => congrFun (hy j j.2) _)
    exact bit_injective (add_right_cancel (mask ▸ masked))
  · -- Flipping both `S` and `ρ_r` goes unnoticed.
    have same : ((deal false).map fun x (v : coalition a b Z) => x v) =
        (deal true).map fun x (v : coalition a b Z) => x v := by
      ext φ
      simp only [deal, Law.bind_map, Law.ex_bind]
      refine (Law.ex_pi_update _ (a + b) _).trans
        (.trans (Law.ex_congr _ fun ω => ?_) (Law.ex_pi_update _ (a + b) _).symm)
      refine (realizes (a + b)).ex_eq_of_flip (A := Z) (by simp [slice, card, accepted]) fun ρ ρ' flipped view =>
        congrArg (Law.ex · φ) (selectorShare_hides ?_ fun j hj => funext fun r => ?_)
      · simp only [Function.update_self, flipped]
        cases (σ (a + b)).secret ρ' <;> rfl
      · by_cases here : r = a + b
        · subst here
          simpa only [Function.update_self] using (Scheme.view_eq_iff _ _ _ _).1 view j hj
        · simp only [Function.update_of_ne here]
    exact (Scheme.mutualInfo_eq_zero_iff _ _).2 ⟨(deal true).map fun x (v : coalition a b Z) => x v, fun s _ =>
      (Scheme.ofDealer_viewGiven deal _ s).trans (by cases s; exacts [same, rfl])⟩

end SuperlinearShares
