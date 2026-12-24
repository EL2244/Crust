import RandomizedEncodings.Garbling.Perfect
import RandomizedEncodings.Garbling.Circuits

/-! # Local encodings

The functions here have the input `z` and further variables `x`, which are the coins of the encodings applied so far. In
a local encoding each bit has one of three simple forms. Each form has degree at most 3, reads at most four bits, and
reads at most one bit of `z`. -/

noncomputable section

namespace RandomizedEncodings

open Complexity

variable {ℓ : ℕ} {σ σ' ι ι' κ ρ β : Type} {N N' D D' s d : ℕ}

/-- A wire is one of the further variables, or a constant. -/
abbrev IsWire (w : (σ → F2) → F2) : Prop := HasDepth (Set.range fun i (x : σ → F2) => x i) 0 w

/-- A wiring puts a wire in the place of each variable. -/
abbrev IsWiring (π : (σ' → F2) → σ → F2) : Prop := HasMapDepth π 0

theorem IsWire.comp {w : (σ → F2) → F2} {π : (σ' → F2) → σ → F2} (hw : IsWire w) (hπ : IsWiring π) :
    IsWire fun x => w (π x) := hw.subst (e := 0) π (Set.forall_mem_range.2 hπ)

/-- The old variables, after new coins have been drawn. -/
abbrev old (x : σ ⊕ ρ → F2) : σ → F2 := fun i => x (.inl i)

theorem isWiring_old : IsWiring (old : (σ ⊕ ρ → F2) → σ → F2) := fun i => .coord (Sum.inl i)

theorem isWire_coin (c : ρ) : IsWire fun x : σ ⊕ ρ → F2 => x (.inr c) := .coord (Sum.inr c)

/-- The three forms. -/
inductive IsSimple : (Str ℓ → (σ → F2) → F2) → Prop
  | label (i : Fin ℓ) {α β} : IsWire α → IsWire β → IsSimple fun z x => α x * F2.ofBool (z i) + β x
  | product {a b c e} : IsWire a → IsWire b → IsWire c → IsWire e → IsSimple fun _ x => a x * (b x * c x) + e x
  | sum {a b c} : IsWire a → IsWire b → IsWire c → IsSimple fun _ x => a x + b x + c x

theorem IsSimple.comp {f : Str ℓ → (σ → F2) → F2} {π : (σ' → F2) → σ → F2} (h : IsSimple f) (hπ : IsWiring π) :
    IsSimple fun z x => f z (π x) := by
  cases h with
  | label i hα hβ => exact .label i (hα.comp hπ) (hβ.comp hπ)
  | product ha hb hc he => exact .product (ha.comp hπ) (hb.comp hπ) (hc.comp hπ) (he.comp hπ)
  | sum ha hb hc => exact .sum (ha.comp hπ) (hb.comp hπ) (hc.comp hπ)

/-- `g` is a perfect encoding of `f` with the new coins `ρ`. It hides the old variables as well as the input. -/
abbrev Randomizes (f : Str ℓ → (σ → F2) → ι → F2) (g : Str ℓ → (σ ⊕ ρ → F2) → κ → F2)
    (decode : (κ → F2) → ι → F2) : Prop :=
  Perfect (fun p : Str ℓ × (σ → F2) => f p.1 p.2) (fun p r => g p.1 (Sum.elim p.2 r)) decode

/-- `f` has a local encoding with at most `N` coins and `N` bits, whose decoder has `N` gates and depth `D`. -/
def HasLocalEncoding (f : Str ℓ → (σ → F2) → ι → F2) (N D : ℕ) : Prop :=
  ∃ (ρ κ : Type) (_ : Finite ρ) (_ : Finite κ) (g : Str ℓ → (σ ⊕ ρ → F2) → κ → F2) (decode : (κ → F2) → ι → F2),
    Nat.card ρ ≤ N ∧ Nat.card κ ≤ N ∧ HasCircuit decode N D ∧ (∀ j, IsSimple fun z x => g z x j) ∧
      Randomizes f g decode

namespace HasLocalEncoding

variable {f f' : Str ℓ → (σ → F2) → ι → F2}

theorem mono (h : HasLocalEncoding f N D) (hN : N ≤ N') (hD : D ≤ D') : HasLocalEncoding f N' D' :=
  let ⟨ρ, κ, iρ, iκ, g, decode, hρ, hκ, hdecode, h⟩ := h
  ⟨ρ, κ, iρ, iκ, g, decode, hρ.trans hN, hκ.trans hN, hdecode.mono hN hD, h⟩

theorem congr (h : HasLocalEncoding f N D) (e : ∀ z x i, f' z x i = f z x i) : HasLocalEncoding f' N D :=
  (funext fun z => funext fun x => funext (e z x) : f' = f) ▸ h

/-- A simple bit encodes itself. -/
theorem of_simple {f : Str ℓ → (σ → F2) → F2} (h : IsSimple f) : HasLocalEncoding (fun z x (_ : Unit) => f z x) 1 0 :=
  ⟨Fin 0, Unit, inferInstance, inferInstance, fun z x _ => f z (old x), fun w => w, by simp, by simp,
    (HasMapDepth.hasCircuit (d := 0) fun j => .coord j).mono (by simp) le_rfl, fun _ => h.comp isWiring_old,
    fun _ _ => rfl, fun _ _ e => ⟨.refl _, fun _ => e⟩⟩

theorem reindex (h : HasLocalEncoding f N D) (e : ι' → ι) (he : Function.Surjective e) :
    HasLocalEncoding (fun z x i => f z x (e i)) N D :=
  let ⟨ρ, κ, iρ, iκ, g, decode, hρ, hκ, hdecode, hg, h⟩ := h
  ⟨ρ, κ, iρ, iκ, g, fun w i => decode w (e i), hρ, hκ, MapInSizeDepth.reindex hdecode e, hg,
    fun p r => funext fun i => congrFun (h.correct p r) (e i),
    fun p p' hp => h.hides p p' (funext (he.forall.2 (congrFun hp)))⟩

/-- Concatenation, with independent coins. -/
theorem concat [Fintype β] {f : β → Str ℓ → (σ → F2) → ι → F2} {N : β → ℕ}
    (h : ∀ b, HasLocalEncoding (f b) (N b) D) :
    HasLocalEncoding (fun z x (i : β × ι) => f i.1 z x i.2) (∑ b, N b) D := by
  choose ρ κ _ _ g decode hρ hκ hdecode hg h using h
  refine ⟨Σ b, ρ b, Σ b, κ b, inferInstance, inferInstance,
    fun z x j => g j.1 z (Sum.elim (old x) fun c => x (.inr ⟨j.1, c⟩)) j.2,
    fun w i => decode i.1 (fun j => w ⟨i.1, j⟩) i.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.card_sigma.trans_le (Finset.sum_le_sum fun b _ => hρ b)
  · exact Nat.card_sigma.trans_le (Finset.sum_le_sum fun b _ => hκ b)
  · exact (MapInSizeDepth.sigma (κ := fun _ => ι) fun b =>
      MapInSizeDepth.rename (hdecode b) (Sigma.mk (β := κ) b)).reindex fun i : β × ι => ⟨i.1, i.2⟩
  · rintro ⟨b, j⟩
    refine (hg b j).comp (π := fun x : σ ⊕ (Σ b, ρ b) → F2 => Sum.elim (old x) fun c => x (.inr ⟨b, c⟩)) ?_
    rintro (i | c)
    exacts [isWiring_old i, isWire_coin _]
  · exact fun p r => funext fun i => congrFun ((h i.1).correct p fun c => r ⟨i.1, c⟩) i.2
  · intro p p' hp
    refine .of_equiv (Equiv.piCurry fun b (_ : ρ b) => F2).symm ?_
    exact (Matched.pi fun b => (h b).hides p p' (funext fun i => congrFun hp (b, i))).mono
      fun r r' e => funext fun j => congrFun (e j.1) j.2

/-- Encoding each bit separately. -/
theorem each [Fintype ι] (h : ∀ i, HasLocalEncoding (fun z x (_ : Unit) => f z x i) N D) :
    HasLocalEncoding f (Fintype.card ι * N) D := by
  simpa using (concat h).reindex (fun i => (i, ())) fun i => ⟨i.1, rfl⟩

/-- Composition: a local encoding of any encoding of `f` is a local encoding of `f`. -/
theorem of_randomizes [Finite ρ] {g : Str ℓ → (σ ⊕ ρ → F2) → κ → F2} {decode : (κ → F2) → ι → F2}
    (h : Randomizes f g decode) (hρ : Nat.card ρ ≤ s) (hdecode : HasCircuit decode s d)
    (hg : HasLocalEncoding g N D) : HasLocalEncoding f (N + s) (D + d) := by
  obtain ⟨ρ', κ', _, _, g', decode', hρ', hκ', hdecode', simple, h'⟩ := hg
  let π (x : σ ⊕ ρ ⊕ ρ' → F2) : (σ ⊕ ρ) ⊕ ρ' → F2 :=
    Sum.elim (Sum.elim (old x) fun c => x (.inr (.inl c))) fun c => x (.inr (.inr c))
  have hπ : IsWiring π := by
    rintro ((i | c) | c)
    exacts [isWiring_old i, isWire_coin _, isWire_coin _]
  refine ⟨ρ ⊕ ρ', κ', inferInstance, inferInstance, fun z x => g' z (π x), _, by rw [Nat.card_sum]; omega, by omega,
    hdecode.comp hdecode', fun j => (simple j).comp hπ, ?_⟩
  exact (Perfect.trans h (h'.comp fun q : (Str ℓ × (σ → F2)) × (ρ → F2) => (q.1.1, Sum.elim q.1.2 q.2))).rename_coins
    (Equiv.sumArrowEquivProdArrow ρ ρ' F2)

end HasLocalEncoding

end RandomizedEncodings
