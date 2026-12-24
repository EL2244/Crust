import WorstCaseLpn.Labels.Garbling

/-! # The key is hard to find (Section 3.1, and Steps 3 to 6 of Sections 8.3 and 9.2)

Make each inactive label like the active one, but with a mask `ζ` in place of the extra noise.

* If `ζ` is uniform, this is the planted distribution with noisy labels (`game_uniform`).
* An attacker does not notice if `ζ` is instead the circuit's own masks `θ` plus noise (`game_indist`).
* With these masks, a reduction can write down both labels without knowing the key, and the key would tell it the secret of the
  blocks (`masks_hide_key`).

The paper has one reduction for each kind of noise. Here one serves for both: it adds independent noise to both labels, as for
constant noise, and repairs rare errors of the circuit with the spare block, as for low noise. A repair is made just like the
equation of a dissenter, so both are cases of `Shares.simulation`. -/

noncomputable section
namespace WorstCaseLpn.Labels
open Complexity Cryptography Finset Matrix Shares

variable {I K Slot : Type} [Fintype I] [Fintype K] [Fintype Slot] {B N r L S : ℕ} {β γ ε p : ℝ}

/-- What the attacker sees, together with the key, if the inactive labels are made with the masks `ζ`. -/
def game (β γ : ℝ) (M : Blocks N B) (C : MaskCircuit I K B N Slot) (ζ : Place I N Slot → F2) :
    Law ((Garbled I K B N Slot × (Place I N Slot → F2 → F2)) × (I × Fin N → F2)) :=
  (coins I K Slot B N β γ).map fun (Φ, ν, e) =>
    (((C, M, message C.1 M Φ + ν ∘ Sum.inl),
      labels (fun ι => key Φ ι.1) (output C Φ + ν ∘ Sum.inr + e) (output C Φ + ν ∘ Sum.inr + ζ)), key Φ)

/-! ## Uniform masks, and masks that look uniform -/

theorem game_uniform (M : Blocks N B) (C : MaskCircuit I K B N Slot) :
    (unif (Place I N Slot → F2)).bind (game β γ M C) = noisyPlanted (garble β γ C M) := Law.ext' fun F => by
  simp only [game, garble, noisyPlanted, Law.ex_bind, Law.ex_map]
  refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun ω => Eq.symm ?_)
  rw [← ex_unif_comp (law_add_left (output C ω.1 + ω.2.1 ∘ Sum.inr))]

/-- **Step 4.** For fixed coins, the game is an affine function of the circuit and the masks. -/
theorem game_indist (fits : Fits I K B N Slot L) {real ideal : Law (MaskCircuit I K B N Slot × (Place I N Slot → F2))}
    (alike : real ≈[S + L ^ 16, ε] ideal) (M : Blocks N B) :
    (real.bind fun q => game β γ M q.1 q.2) ≈[S, ε] ideal.bind fun q => game β γ M q.1 q.2 := by
  simp only [game, ← Law.bind_pure_comp, Law.bind_comm real, Law.bind_comm ideal]
  refine Indist.bind _ fun ω => alike.map (IsAffine.hasCirc ?_) (Nat.add_le_add_left (by size_bound fits) S)
  unfold labels message output share vecMul mulVec dotProduct
  simp only [Pi.add_apply]
  refine .prodMk (.prodMk (by fun_prop) (.pi fun ι => .pi fun b => ?_)) (.const _)
  split_ifs <;> fun_prop

/-! ## The reduction -/

/-- The equation that the reduction uses: one of the gate's block for a voter, and one of the spare block for a label. -/
def source : Ballot K B N ⊕ Place I N Slot → Option (Fin B) × Fin N :=
  Sum.elim (fun p => (some p.1.1, p.1.2)) fun ι => (none, ι.1.2)

def rows (M : Blocks N B) (j : Option (Fin B) × Fin N) : Str N := M j.1 j.2

/-- What the reduction is given, together with the secret that it has to find. -/
def equations (β : ℝ) (𝒟 : Law (Blocks N B × Str N)) : Law ((Blocks N B × (Option (Fin B) × Fin N → F2)) × Str N) :=
  𝒟.bind fun d => (noise (Option (Fin B) × Fin N) β).map fun e => ((d.1, fun j => rows d.1 j ⬝ᵥ d.2 + e j), d.2)

section
variable [DecidableEq I] (C : MaskCircuit I K B N Slot) (θ : Place I N Slot → F2)

/-- The sums of wires whose shares get an equation: a gate plus a voter, and an output plus the product that it should equal.
Their values are nearly always 0. -/
def discrepancy : Ballot K B N ⊕ Place I N Slot → Wire I B → F2 :=
  Sum.elim (fun p => (Pi.single (Sum.inr p.1.1) 1 : Wire I B → F2) + C.1 p.1.1 p.2)
    fun ι => C.2 ι + (Pi.single (Sum.inl ι.1.1) (θ ι) : Wire I B → F2)

/-- **Equation (3.1).** Noisy right sides `y` for these equations give the message and the labels for both values `b`. -/
def assemble (M : Blocks N B) (y : Ballot K B N ⊕ Place I N Slot → F2) (extra : Place I N Slot → F2 → F2) :
    Garbled I K B N Slot × (Place I N Slot → F2 → F2) :=
  ((C, M, fun p => y (.inl p)), fun ι b => y (.inr ι) + θ ι * b + extra ι b)

/-- The reduction knows the values `val` of the wires, so it can imitate these right sides from the equations that it is given. -/
def reduction (val : Wire I B → F2) (ω : (Wire I B → Str N) × (Ballot K B N ⊕ Place I N Slot → F2))
    (extra : Place I N Slot → F2 → F2) (given : Blocks N B × (Option (Fin B) × Fin N → F2)) :=
  assemble C θ given.1 (imitation source (discrepancy C θ) val (rows given.1) given.2 ω) extra

/-- The extra noise completes the mask in the inactive label, and is only a nuisance in the active one. -/
theorem game_masks {M : Blocks N B} (spare : M none = 1) :
    ((noise (Place I N Slot) β).bind fun e => game β γ M C (θ + e)) = ((noise F2 β).iid (Place I N Slot)).bind fun extra =>
      ((unif (Wire I B → Str N)).bind fun Φ => (noise (Ballot K B N ⊕ Place I N Slot) γ).map fun ν =>
        (Φ, published source (discrepancy C θ) (rows M) Φ + ν)).map fun q => (assemble C θ M q.2 extra, key q.1) := by
  refine Law.ext' fun F => ?_
  simp only [game, coins, Law.ex_bind, Law.ex_map, Law.ex_prod]
  rw [Law.ex_comm, Law.ex_comm (Law.iid _ _)]
  refine Law.ex_congr _ fun Φ => ?_
  have voter (p : Ballot K B N) : published source (discrepancy C θ) (rows M) Φ (.inl p) = message C.1 M Φ p := by
    simp only [published, discrepancy, Sum.elim_inl, share, add_vecMul, single_one_vecMul]
    rfl
  have label (ι : Place I N Slot) : published source (discrepancy C θ) (rows M) Φ (.inr ι) = output C Φ ι + θ ι * key Φ ι.1 := by
    change (M none *ᵥ share Φ (C.2 ι + (Pi.single (Sum.inl ι.1.1) (θ ι) : Wire I B → F2))) ι.1.2 = _
    rw [spare, one_mulVec, share, add_vecMul, single_vecMul]
    rfl
  have order : (noise F2 β).iid (Place I N Slot) = (noise _ β).bind fun e => (noise _ β).map (labels (fun ι => key Φ ι.1) e) :=
    (labels_iid _ _).symm
  rw [Law.ex_comm, Law.ex_comm (Law.iid _ _)]
  simp only [order, Law.ex_bind, Law.ex_map, assemble, Pi.add_apply, voter, label]
  refine Law.ex_congr _ fun ν => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun e => Law.ex_congr _ fun e' => ?_)
  refine congrArg (fun Y => F ((_, Y), _)) (funext₂ fun ι b => ?_)
  simp only [labels, Pi.add_apply, Function.comp_apply]
  exact (by decide : ∀ b c out ν e θ e' : F2,
    (if b = c then out + ν + e else out + ν + (θ + e')) = out + θ * c + ν + θ * b + if b = c then e else e') _ _ _ _ _ _ _

variable {C θ} {val : Wire I B → F2}

/-- A real equation is needed only for a dissenter or for an error of the circuit. -/
theorem few_are_real (unanimous : Unanimous r C.1 val)
    (errors : ∀ i, #{p : I × Slot | C.2 ((p.1, i), p.2) ⬝ᵥ val ≠ val (.inl p.1) * θ ((p.1, i), p.2)} ≤ r) :
    ∀ j, #{t | source t = j ∧ discrepancy C θ t ⬝ᵥ val ≠ 0} ≤ r
  | (some g, i) => by
    refine (card_le_card_of_surjOn (fun t => .inl ((g, i), t)) fun t mem => ?_).trans (unanimous g).le
    obtain ⟨used, real⟩ := (mem_filter.1 (mem_coe.1 mem)).2
    rcases t with ⟨⟨g, i⟩, t⟩ | ι <;> cases used
    exact ⟨t, by simpa [discrepancy, add_dotProduct, LinearBits.add_eq_zero, eq_comm (a := val _)] using real, rfl⟩
  | (none, i) => by
    refine (card_le_card_of_surjOn (fun p => .inr ((p.1, i), p.2)) fun t mem => ?_).trans (errors i)
    obtain ⟨used, real⟩ := (mem_filter.1 (mem_coe.1 mem)).2
    rcases t with p | ⟨⟨o, i⟩, s⟩ <;> cases used
    exact ⟨(o, s), by simpa [discrepancy, add_dotProduct, LinearBits.add_eq_zero, mul_comm] using real, rfl⟩

/-- **The reduction plays the game perfectly,** with the shares `Ψ + val • ξ` that it does not know. -/
theorem reduction_plays_game (β0 : 0 < β) (β1 : β ≤ 1) (r0 : 0 < r) {𝒟 : Law (Blocks N B × Str N)}
    (spare : ∀ d ∈ 𝒟.support, d.1 none = 1) (few : ∀ j, #{t | source t = j ∧ discrepancy C θ t ⬝ᵥ val ≠ 0} ≤ r) :
    ∃ choices : Law ((Wire I B → Str N) × (Ballot K B N ⊕ Place I N Slot → F2)),
      (𝒟.bind fun d => (noise (Place I N Slot) β).bind fun e => game β (β / r) d.1 C (θ + e)) =
        ((noise F2 β).iid (Place I N Slot)).bind fun extra => choices.bind fun ω =>
          (equations β 𝒟).map fun q => (reduction C θ val ω extra q.1, key (sharesOf ω.1 val q.2)) := by
  obtain ⟨choices, imitates⟩ := simulation source (discrepancy C θ) val β0 β1 r0 few
  refine ⟨choices, (Law.bind_congr_support _ fun d possible =>
    (game_masks C θ (spare d possible)).trans (by rw [← imitates (rows d.1) d.2])).trans ?_⟩
  simp only [equations, reduction, Law.bind_map, Law.map_map, Law.bind_comm 𝒟]

/-- For fixed coins the reduction is affine, so it has a small circuit. -/
theorem isAffine_reduction (ω extra) : IsAffine (reduction C θ val ω extra) := by
  have entries : IsAffine (rows : Blocks N B → _) := .of_additive fun _ _ => rfl
  have answers : IsAffine fun q : (Option (Fin B) × Fin N → Str N) × (Option (Fin B) × Fin N → F2) =>
      imitation source (discrepancy C θ) val q.1 q.2 ω := by
    unfold imitation published dotProduct
    fun_prop
  have view : IsAffine fun q : Blocks N B × (Ballot K B N ⊕ Place I N Slot → F2) => assemble C θ q.1 q.2 extra := by
    unfold assemble
    fun_prop
  exact view.comp (IsAffine.id.fst.prodMk (answers.comp ((entries.comp IsAffine.id.fst).prodMk IsAffine.id.snd)))

end

/-- **Steps 5 and 6.** If the masks are the circuit's own, then whoever finds the key finds the secret of the blocks. -/
theorem masks_hide_key (fits : Fits I K B N Slot L) (β0 : 0 < β) (β1 : β ≤ 1) (r0 : 0 < r) {𝒟 : Law (Blocks N B × Str N)}
    (spare : ∀ d ∈ 𝒟.support, d.1 none = 1) (hard : Unpredictable (equations β 𝒟) (S + L ^ 16) p)
    {C : MaskCircuit I K B N Slot} {θ : Place I N Slot → F2} (computes : ComputesMasks r C θ) :
    Unpredictable (𝒟.bind fun d => (noise (Place I N Slot) β).bind fun e => game β (β / r) d.1 C (θ + e)) S p := by
  have := Classical.decEq I
  obtain ⟨-, val, unanimous, ⟨o, one⟩, errors⟩ := computes
  obtain ⟨choices, plays⟩ := reduction_plays_game β0 β1 r0 spare (few_are_real unanimous errors)
  rw [plays]
  refine unpredictable_bind _ fun extra _ => unpredictable_bind _ fun ω _ => ?_
  -- The share of an input with the value 1 is `Ψ + ξ`.
  have solve : IsAffine fun (c : I × Fin N → F2) i => ω.1 (.inl o) i + c (o, i) := by fun_prop
  exact unpredictable_map hard (g := fun ξ => key (sharesOf ω.1 val ξ)) (isAffine_reduction ω extra).hasCirc solve.hasCirc
    (fun ξ => by simp [key, sharesOf, one, LinearBits.add_add_cancel_left]) (Nat.add_le_add_left (by size_bound fits) S)

/-- **The key is hard to find from its noisy labels,** for a random circuit that computes pseudorandom masks, and hard blocks. -/
theorem noisy_labels_hide_key (fits : Fits I K B N Slot L) (β0 : 0 < β) (β1 : β ≤ 1) (r0 : 0 < r)
    (masks : HasMaskCircuit I K r B N Slot β (S + L ^ 18) ε) (blocks : HardBlocks N B β (S + L ^ 18) p) :
    ∃ setup : Law (MaskCircuit I K B N Slot × Blocks N B), (∀ q ∈ setup.support, Acyclic q.1.1 ∧ ∀ g, IsUnit (q.2 g)) ∧
      Unpredictable (noisyPlanted (setup.bind fun q => garble β (β / r) q.1 q.2)) S (p + ε) := by
  obtain ⟨𝒞, computes, pseudorandom⟩ := masks
  obtain ⟨𝒟, invertible, hard⟩ := blocks
  have own_masks := unpredictable_bind 𝒞 fun q possible => masks_hide_key (S := S) fits β0 β1 r0 (fun d h => (invertible d h).1)
    (hard.mono (Nat.add_le_add_left (by size_bound fits) S) le_rfl) (computes q possible)
  have unnoticed := Indist.bind 𝒟 fun d => game_indist (β := β) (γ := β / r) (S := S + 2 * len (I × Fin N → F2)) fits
    (Indist.mono pseudorandom ((add_assoc ..).trans_le (Nat.add_le_add_left (by size_bound fits) S)) le_rfl) d.1
  rw [Law.bind_comm] at own_masks
  have uniform_masks := unpredictable_of_indist own_masks unnoticed
  simp only [Law.prod_bind, game_uniform, Law.bind_map, Law.map_map, Law.map_const, Law.bind_bind, Law.pure_bind] at uniform_masks
  refine ⟨𝒟.bind fun d => 𝒞.map fun q => (q.1, d.1), fun _ possible => ?_, uniform_masks⟩
  obtain ⟨d, hd, possible⟩ := Law.mem_support_bind.1 possible
  obtain ⟨q, hq, rfl⟩ := Law.mem_support_map.1 possible
  exact ⟨(computes q hq).1, (invertible d hd).2⟩

end WorstCaseLpn.Labels
