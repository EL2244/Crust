import RandomizedEncodings.Stacking.Runs
import RandomizedEncodings.Stacking.Swaps

/-!
# The stack as a linear encoding with public state (Section 8.3)

If the decoder knows the symbols and `ψ` is a sum of symbols, nothing has to be masked, and every step of the stacking
is linear. We open half of the runs, and shift by swaps.
-/

noncomputable section

namespace RandomizedEncodings.Stacking

open Complexity Finset

variable {b k ν n p T D : ℕ} {Y Ω K In ι ρ : Type}

/-- The entries are linear in the input string. -/
def Entries.IsLinear (entry : Entries b Ω K In) : Prop :=
  ∀ str str' j c s, entry (str + str') j c s = entry str j c s + entry str' j c s

/-- The entries of the tables of a run, as they are. -/
def plainEntry (q : Ω → Y → F2) (ψ : Y → F2) (E : Encoder Y ι ρ (K × (Fin b → Ω))) : Entries b Ω K (Input ι ρ) :=
  fun str j c _ => table (fun y l => q (j.2 l) y) (run E ψ 0 str · j) c

theorem run_add {κ : Type} {E : Encoder Y ι ρ κ} (hE : ∀ a a' r r', E (a + a') (r + r') = E a r + E a' r') (ψ : Y → F2)
    (flip : F2) (str str' : Input ι ρ → F2) : run E ψ flip (str + str') = run E ψ flip str + run E ψ flip str' :=
  hE (fun y i => str (.inl (ψ y + flip, i))) (fun y i => str' (.inl (ψ y + flip, i))) (fun c => str (.inr c))
    fun c => str' (.inr c)

namespace Layout

variable (L : Layout b k) (sharing : Sharing L.Copy L.opened L.closed ν)

theorem strings_add (values values' : F2 → L.Label ν Ω ι → F2) (r r' : L.Coin ν Ω ι ρ → F2) :
    L.strings sharing (fun t i => values t i + values' t i) (r + r') =
      L.strings sharing values r + L.strings sharing values' r' := by
  funext l β ζ pos
  obtain g | c := pos
  · have : L.message (fun t i => values t i + values' t i) (r + r') β g =
        L.message values r β g + L.message values' r' β g := by
      funext ⟨j, l⟩
      cases j <;> rfl
    simp only [strings, this, map_add, Pi.add_apply]
  · rfl

theorem view_add {entry : Entries b Ω K In} (h : entry.IsLinear) (x : Ω → F2)
    (strings strings' : Fin ν → L.Bucket Ω → L.Copy → In → F2) :
    L.view entry x (strings + strings') = L.view entry x strings + L.view entry x strings' := by
  funext j
  obtain ⟨⟨β, pos⟩, l, o⟩ | ⟨cube, l, σ⟩ := j
  · rfl
  · simp only [Pi.add_apply, view, cell, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => h _ _ _ _ _

theorem unstack_add {entry : Entries b Ω K In} (h : entry.IsLinear) (x : Ω → F2) (w w' : L.Result ν Ω K In → F2)
    (l : Fin ν) (β : L.Bucket Ω) (u : Fin L.closed) :
    L.unstack entry x (w + w') l β u = L.unstack entry x w l β u + L.unstack entry x w' l β u := by
  have term (β o j s) : entryAt entry x (L.openedString (w + w') l β o) j s =
      entryAt entry x (L.openedString w l β o) j s + entryAt entry x (L.openedString w' l β o) j s :=
    h (L.openedString w l β o) (L.openedString w' l β o) _ _ _
  funext j
  simp only [unstack, clean, term, Pi.add_apply, sum_add_distrib]
  exact add_add_add_comm _ _ _ _

theorem decode_add {entry : Entries b Ω K (Input ι ρ)} (h : entry.IsLinear)
    (dec : (K × (Fin b → Ω) → F2) →ₗ[F2] ι → F2) (x : Ω → F2) (t : F2) (w w' : L.Result ν Ω K (Input ι ρ) → F2) :
    L.decode sharing dec entry x t (w + w') = L.decode sharing dec entry x t w + L.decode sharing dec entry x t w' := by
  have found (β i l j) : L.findShare dec entry x t (w + w') β i l j =
      L.findShare dec entry x t w β i l j + L.findShare dec entry x t w' β i l j := by
    obtain o | u := j
    · rfl
    · simp only [findShare, L.unstack_add h, map_add, Pi.add_apply]
  funext ⟨⟨β, u, l⟩, i⟩
  simp only [decode, found, Pi.add_apply]
  exact congrFun (sharing.recover.map_add _ _) _

/-- A linear encoding of a key for a sum of symbols by lookups gives one of a longer key by shift calls. -/
theorem linearlyEncodes_by_shifts [Finite Ω] [Finite K] [Finite ι] [Finite ρ] {q : Ω → Y → F2} {ψ : Y → F2}
    {E : Encoder Y ι ρ (K × (Fin b → Ω))} {dec : (K × (Fin b → Ω) → F2) →ₗ[F2] ι → F2} (hp : 4 * b ^ 2 ≤ p)
    (hΩ : Nat.card Ω ≤ 2 ^ n) (f : (Ω → F2) →ₗ[F2] F2) (hf : ∀ y, f (q · y) = ψ y)
    (hE : IsEncoding (key ι ψ) (calls fun j => lookup fun y l => q (j.2 l) y) E fun _ => dec)
    (linear : ∀ a a' r r', E (a + a') (r + r') = E a r + E a' r') (hT : EncoderDepth E T) (hD : HasMapDepth dec D) :
    LinearlyEncodes q (key (L.Label (2 ^ p) Ω ι) ψ) (L.shiftCalls q (2 ^ p) K (Input ι ρ) fun _ (_ : Unit) => 1)
      (n + T + D + 7 * p + 3) := by
  obtain ⟨sharing⟩ := L.nonempty_sharing hp
  have wanted (y str j) : entryAt (plainEntry q ψ E) (q · y) str j 0 = run E ψ 0 str y j := by
    rw [entryAt, zero_add]
    exact table_apply (hE.mem _ (mem_key ψ fun t i => str (.inl (t + 0, i))) _ j) y
  have entries : (plainEntry q ψ E).IsLinear := fun str str' j c s => by
    simp only [plainEntry, run_add linear, Pi.add_apply, table_add]
  refine ⟨L.Coin (2 ^ p) Ω ι ρ, inferInstance,
    fun a r y => L.view (plainEntry q ψ E) (q · y) (L.strings sharing (fun t i => table ψ (a · i) t) r),
    fun x => L.decode sharing dec (plainEntry q ψ E) x (f x),
    ⟨L.card_coin hE.card_coins, fun a _ r => ?_, fun a ha r y => ?_,
      fun a _ y r r' => L.coins_determined sharing hE (wanted y) (fun _ _ _ _ => rfl) _⟩,
    fun a a' r r' => funext fun y => ?_, fun x => L.decode_add sharing entries dec x (f x), fun i => ?_⟩
  · simpa only [add_zero] using L.view_mem q (fun _ => 0) (entry := plainEntry q ψ E) (γ := fun _ (_ : Unit) => 1)
      (fun strings cube c => ⟨fun _ => L.cell (plainEntry q ψ E) strings cube c 0, fun σ => by
        rw [Fintype.sum_unique, one_mul]; rfl⟩) (L.strings sharing (fun t i => table ψ (a · i) t) r)
  · have correct := L.decode_view sharing hE (wanted y) (fun _ _ _ _ => rfl) (fun t i => table ψ (a · i) t) r
    rw [add_zero] at correct
    simp only [hf, correct]
    exact funext fun i => table_apply (ha i) y
  · simp only [Pi.add_apply, table_add]
    rw [L.strings_add, L.view_add entries]
  · let X := Ω ⊕ L.Result (2 ^ p) Ω K (Input ι ρ) → F2
    have unstacked := L.unstack_depth (e := 0 + T) (x := fun (w : X) ω => w (.inl ω)) (w := fun w j => w (.inr j))
      (entry := fun _ => plainEntry q ψ E) hp (fun _ => .coord _) (fun _ => .coord _)
      fun l β o j c s => .table _ (fun y => run_depth hT (fun _ => .coord _) ψ 0 y j) c
    exact (L.decode_depth sharing (e := n + T + D + 3 * p + 1) hp le_rfl (fun _ => .coord _)
      ((form_depth f hΩ (x := fun (w : X) ω => w (.inl ω)) fun _ => .coord _).mono (by omega)) (fun _ => .coord _)
      (fun l β u i => (hD.apply (unstacked l β u) i).mono (by omega)) i).mono (by omega)

/-- If half of the runs are opened, the swaps cost `O(p)` labels for each lookup of a closed run. -/
theorem shiftCalls_from_labels [Finite Ω] [Nonempty Ω] [Finite K] [Finite In] (L : Layout b 1) (q : Ω → Y → F2)
    (hp : 4 * b ^ 2 ≤ p) (hIn : Nat.card In ≤ 2 * Nat.card (K × (Fin b → Ω))) :
    ∃ (m' : ℕ) (symbol : Fin m' → Ω), m' ≤ (12 * p + 3) * (L.openedRuns ν Ω * Nat.card (K × (Fin b → Ω))) ∧
      LinearlyEncodes q (L.shiftCalls q ν K In fun _ (_ : Unit) => 1) (calls fun j => label (q (symbol j)))
        (3 * p + 1) := by
  obtain ⟨κ, _, ω, hκ, opened⟩ := batches_from_labels (A := L.Bucket Ω × In) (ν := ν) (p := p) q (fun α => α.1.2)
    (fun α o => L.offset α.1.1 (.inl o)) (by rw [Nat.card_fin]; have := L.add_rest; omega)
  obtain ⟨κ', _, ω', hκ', cells⟩ := batches_from_labels (A := K × (Position b → Ω)) (ν := ν) q (fun cube => cube.2)
    (fun _ => L.spot) ((card_position b).trans_le hp)
  have e : Fin (Nat.card κ + Nat.card κ') ≃ κ ⊕ κ' := (Finite.equivFinOfCardEq Nat.card_sum).symm
  refine ⟨_, fun j => Sum.elim ω ω' (e j), (Nat.add_le_add hκ hκ').trans ?_,
    ((opened.both cells).trans (.rename e _)).mono (by omega)⟩
  rw [L.card_cubes, L.cube_eq]
  generalize Nat.card (K × (Fin b → Ω)) = n at hIn ⊢
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  rw [show L.closed = L.opened by simpa using L.closed_eq, ← L.opened_eq]
  calc _ = L.openedRuns ν Ω * ((2 * p + 1) * Nat.card In + (8 * p + 1) * n) := by rw [openedRuns]; ring
    _ ≤ L.openedRuns ν Ω * ((2 * p + 1) * (2 * n) + (8 * p + 1) * n) := by gcongr
    _ = _ := by ring

end Layout

end RandomizedEncodings.Stacking
