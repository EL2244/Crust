import RandomizedEncodings.Stacking.Linear

/-!
# Masking a linear state (Proposition 8.3 (b))

A linear encoding with public state can be applied at a masked state, which is given to the decoder. The paper masks
the state by a random codeword. We mask every symbol by a coin of its own, and then project to the span of the
codewords. This needs no basis, and no linear structure on the states.
-/

noncomputable section

namespace RandomizedEncodings.Stacking

open Complexity Finset

variable {Y Ω N ι κ : Type} {q : Ω → Y → F2} {n r e D : ℕ}

/-- A family extends to a family of linear forms on all words, which agree with it on the codewords. -/
theorem exists_linear_family [Fintype Ω] {v : N → Y → F2} (hq : IsFamily q n r v) :
    ∃ (q' : Ω → (Ω → F2) →ₗ[F2] F2) (v' : N → (Ω → F2) → F2),
      IsFamily (fun ω => q' ω) n r v' ∧ (∀ ω y, q' ω (q · y) = q ω y) ∧
      ∀ ψ ∈ Submodule.span F2 (Set.range v), ∃ f : (Ω → F2) →ₗ[F2] F2,
        ⇑f ∈ Submodule.span F2 (Set.range v') ∧ ∀ y, f (q · y) = ψ y := by
  classical
  let code := Submodule.span F2 (Set.range fun y ω => q ω y)
  obtain ⟨project, hproject⟩ := code.subtype.exists_leftInverse_of_injective code.ker_subtype
  let q' (ω : Ω) : (Ω → F2) →ₗ[F2] F2 := LinearMap.proj ω ∘ₗ code.subtype ∘ₗ project
  have agree (ω y) : q' ω (q · y) = q ω y :=
    congrArg (fun x : code => x.1 ω) (LinearMap.congr_fun hproject ⟨_, Submodule.subset_span ⟨y, rfl⟩⟩)
  have forms (i) : ∃ f : (Ω → F2) →ₗ[F2] F2, Represents (fun ω => q' ω) r f ∧ ∀ y, f (q · y) = v i y := by
    obtain ⟨s, A, B, hs, h⟩ := hq.represents i
    have := hq.nonempty
    have first : Fin s := ⟨0, Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hs)⟩
    let M := linearOfAdd (fun x : Ω → F2 => B * Matrix.diagonal x * A) fun x x' => by
      rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]; rfl
    have onCodewords (y) : M (q · y) = v i y • 1 := h y
    have scalar (x) (hx : x ∈ code) : ∃ c : F2, c • 1 = M x :=
      Submodule.mem_span_singleton.1 <| (Submodule.span_le (p := (Submodule.span F2 {1}).comap M)).2
        (Set.range_subset_iff.2 fun y => Submodule.mem_span_singleton.2 ⟨_, (onCodewords y).symm⟩) hx
    refine ⟨linearOfAdd (fun x => M (q' · x) first first) fun x x' => ?_, ⟨s, A, B, hs, fun x => ?_⟩, fun y => ?_⟩
    · simp only [map_add (q' _)]
      exact congrArg (· first first) (M.map_add (q' · x) (q' · x'))
    · obtain ⟨c, hc⟩ := scalar (q' · x) (project x).2
      show M (q' · x) = M (q' · x) first first • 1
      simp [← hc]
    · show M (q' · (q · y)) first first = _
      simp [agree, onCodewords]
  choose f hf hv using forms
  refine ⟨q', fun i => f i, ⟨hq.nonempty, hq.card_le, hf⟩, agree, fun ψ hψ => ?_⟩
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hψ
  exact ⟨c.sum fun i a => a • f i, Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, by simp [Finsupp.sum]⟩,
    by simp [Finsupp.sum, hv]⟩

/-- Removing the public state costs one label of each symbol. -/
theorem LinearlyEncodes.mask [Finite Ω] [Finite ι] [Finite κ] {q' : Ω → (Ω → F2) →ₗ[F2] F2} {f : (Ω → F2) →ₗ[F2] F2}
    {ψ : Y → F2} {symbol : κ → Ω}
    (h : LinearlyEncodes (fun ω => q' ω) (key ι f) (calls fun j => label (q' (symbol j))) D)
    (hq : ∀ ω y, q' ω (q · y) = q ω y) (hf : ∀ y, f (q · y) = ψ y) (hΩ : Nat.card Ω ≤ 2 ^ n) (hκ : Nat.card κ ≤ 2 ^ e) :
    EncodedBy (key ι ψ) (labelsOf (Set.range q)) (Nat.card Ω + Nat.card κ) (n + e + 5) (n + D) := by
  obtain ⟨ρ, _, E, d, hE, linear, -, depth⟩ := h
  let mask (r : Ω ⊕ ρ → F2) : Ω → F2 := fun ω => r (.inl ω)
  -- The key, translated to the masked state, and the coins.
  let input (a : Y → ι → F2) (r : Ω ⊕ ρ → F2) : Input ι ρ → F2 :=
    Sum.elim (fun g => table ψ (a · g.2) (g.1 + f (mask r))) fun c => r (.inr c)
  have admissible (str : Input ι ρ → F2) := mem_key f fun t i => str (.inl (t + 0, i))
  have translate (str y μ j) : run E f 0 str ((q · y) + μ) j =
      table (q' (symbol j)) (run E f 0 str · j) (q (symbol j) y + q' (symbol j) μ) := by
    rw [← hq (symbol j) y, ← map_add]
    exact (table_apply (hE.mem _ (admissible str) _ j) _).symm
  refine ⟨Ω ⊕ κ, inferInstance, fun j => label (q (Sum.elim id symbol j)), Nat.card_sum.le, fun _ => ⟨_, ⟨_, rfl⟩, rfl⟩,
    Ω ⊕ ρ, inferInstance, fun a r y => Sum.elim ((q · y) + mask r) (run E f 0 (input a r) ((q · y) + mask r)),
    fun w => d (q' · fun ω => w (.inl ω)) fun j => w (.inr j),
    ⟨?coins, ?labels, ?correct, ?injective⟩, ?encoder, ?decoder⟩
  case coins => rw [Nat.card_sum, Nat.card_sum, ← hE.card_coins, add_left_comm]
  case labels =>
    rintro a - r (ω | j) y y' same
    · exact congrArg (· + mask r ω) same
    · simp only [Sum.elim_inr, translate] at same ⊢
      rw [same]
  case correct =>
    refine fun a ha r y => (hE.correct _ (admissible (input a r)) (fun c => r (.inr c)) ((q · y) + mask r)).trans
      (funext fun i => ?_)
    simp only [input, Sum.elim_inl, add_zero, map_add, hf, Complexity.add_add_cancel_right]
    exact table_apply (ha i) y
  case injective =>
    intro a _ y r r' same
    have masks : mask r = mask r' := funext fun ω => add_left_cancel (a := q ω y) (congrFun same (.inl ω))
    have results := funext fun j => congrFun same (.inr j)
    simp only [Sum.elim_inr, Sum.elim_inl, run, input, masks] at results
    have coins := hE.injective _ (admissible (input a r')) _ _ _ results
    exact funext (Sum.rec (congrFun masks) (congrFun coins))
  case encoder =>
    have ofMask (g : (Ω → F2) →ₗ[F2] F2) : HasDepth (encoderInputs Y ι (Ω ⊕ ρ)) n fun z => g (mask z.2) :=
      form_depth g hΩ fun _ => .coin _
    have inputs : ∀ pos, HasDepth (encoderInputs Y ι (Ω ⊕ ρ)) (n + 2) fun z => input z.1 z.2 pos
      | .inl g => HasDepth.select_bit (ofMask f) fun t => .table ψ (HasDepth.argument · g.2) (g.1 + t)
      | .inr _ => .coin _
    have runs (x) := (HasMapDepth.of_linear (k := e + 1)
      (linearOfAdd (run E f 0 · x) fun _ _ => congrFun (run_add linear f 0 _ _) x)
      ((card_input_le hE.card_coins).trans (by omega))).apply inputs
    rintro y (ω | j)
    · exact (HasDepth.const (q ω y)).add (.coin _)
    · exact ((HasDepth.select_bit ((ofMask (q' (symbol j))).mono (by omega)) fun t =>
        .table (q' (symbol j)) (runs · j) (q (symbol j) y + t)).congr fun _ => translate _ _ _ _).mono (by omega)
  case decoder =>
    refine depth.apply (a := fun w : Ω ⊕ κ → F2 => Sum.elim (q' · fun ω => w (.inl ω)) fun j => w (.inr j)) ?_
    rintro (ω | j)
    exacts [form_depth (q' ω) hΩ fun _ => .coord _, .coord _]

end RandomizedEncodings.Stacking
