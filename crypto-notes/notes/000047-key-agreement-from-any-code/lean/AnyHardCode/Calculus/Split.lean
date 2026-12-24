import AnyHardCode.Calculus.Gadgets
import AnyHardCode.Calculus.Linear

/-! # Cases on a share

A witness for a gate either vanishes at the input `i`, or it shows that this input is true. This is the use that the paper
makes of the parameters of its quadratic rule. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {F : Type} [Field F] [Fintype F] [Coded F] {ι : Type} [Fintype ι] [Coded ι]

/-- The sharings that vanish on the inputs in `S`. -/
@[efficient] def Gate.without (Ξ : Gate F ι) (S : Finset ι) : Gate F ι :=
  Ξ ⊓ Gate.ofEquations (fun _ c (i : S) => c i.1) fun _ _ _ _ _ _ => rfl

@[simp] theorem Gate.shares_without {Ξ : Gate F ι} {S : Finset ι} {s : F} {c : ι → F} :
    (Ξ.without S).Shares s c ↔ Ξ.Shares s c ∧ ∀ i ∈ S, c i = 0 := by simp [without]

/-- A writing for a disjunction, from writings of two summands. -/
def joinOr (A B : Line F) (x : A.Data) (y : B.Data) : (A ⋎ B).Data := join _ (cond · A B) 0 fun | true => x | false => y

efficient joinOr by exact join.efficient (by polytime) (.pi_const fun | true => hx | false => hy)

theorem holds_joinOr {A B : Line F} {x : A.Data} {y : B.Data} {u v w : F} (hx : A.Holds u x) (hy : B.Holds v y)
    (sum : u + v = w) : (A ⋎ B).Holds w (joinOr A B x y) :=
  holds_join (c := (cond · u v)) (by simpa [Fintype.sum_bool] using sum) fun | true => hx | false => hy

open Classical in
/-- The main case, in which some sharing `shift` of 0 is 1 at `i`. Alice splits her secret into summands `σ γ`, and returns
`σ γ` times `c + γ shift` for each `γ`, padded. Exactly one of these vectors vanishes at `i`. Bob uses that one for the first
disjunct, and the entries of the others at `i` for the second. -/
@[efficient] def splitRound (Ξ : Gate F ι) (A : ι → Line F) (i : ι) (one shift : ι → F) (witness : (Ξ.without {i}).Shares 1 one)
    (neutral : Ξ.Shares 0 shift) (unit : shift i = 1) : gate Ξ A ⊢ gate (Ξ.without {i}) A ⋎ ⋁ _ : F, A i :=
  standardRound Ξ (fun i => A i) _ one (Gate.shares_without.1 witness).1 (fun k : F × ι => k.2)
    (fun s => (summands s).bind fun σ => (Law.pi fun _ : F => (Ξ.without {i}).sharings one 0).map fun μ k =>
      (σ k.1, σ k.1 * k.1 * shift k.2 + μ k.1 k.2))
    (fun u c r => ((gate (Ξ.without {i}) A).rewrite u⁻¹ 0 (join _ A 0 fun j => r (-c i, j))).bind fun x =>
      (Law.pi fun γ : F => (A i).rewrite (c i + γ)⁻¹ 0 (r (γ, i))).map fun y =>
        joinOr _ (⋁ _ : F, A i) x (join _ (fun _ => A i) 0 y))
    (fun c h s => by
      let padded (σ γ : F) := ((Ξ.without {i}).sharings one 0).map fun μ j => σ * c j + (σ * γ * shift j + μ j)
      have same (σ : F → F) (γ : F) : padded ((if γ = -c i then s else 0) + σ γ) γ = padded (σ γ) γ := by
        split_ifs with hγ
        · have vanishes : (Ξ.without {i}).Shares 0 fun j => s * (c j + γ * shift j) :=
            Gate.shares_without.2 ⟨by simpa using (h.add (neutral.mul γ)).mul s, by simp [hγ, unit]⟩
          have := Gate.sharings_shift vanishes one 0 fun μ => .pure fun j => σ γ * c j + (σ γ * γ * shift j + μ j)
          rw [add_zero] at this
          exact (Law.map_congr _ fun μ => funext fun j => by ring).trans this
        · rw [zero_add]
      have rails (σ : F → F) : ((Law.pi fun _ : F => (Ξ.without {i}).sharings one 0).map fun μ (k : F × ι) =>
          σ k.1 * c k.2 + (σ k.1 * k.1 * shift k.2 + μ k.1 k.2)) =
          (Law.pi fun γ => padded (σ γ) γ).map fun w k => w k.1 k.2 := by
        simp only [padded, Law.pi_map, Law.map_map]
      simp only [Law.bind_map, Law.map_map, rails]
      rw [summands_bind s (-c i)]
      simp only [same])
    (fun u real c h s o offered r holds d mem => by
      simp only [Law.mem_support_bind, Law.mem_support_map, Law.mem_support_pi] at offered mem
      obtain ⟨σ, drawn, μ, pads, rfl⟩ := offered
      obtain ⟨x, hx, y, hy, rfl⟩ := mem
      have pad (γ : F) : Ξ.Shares 0 (μ γ) ∧ μ γ i = 0 := by simpa using Gate.shares_of_mem witness (pads γ)
      refine holds_joinOr (u := σ (-c i)) (v := s - σ (-c i)) ?_ ?_ (by ring)
      · refine Line.Holds.rewrite (v := u * σ (-c i)) (holds_join (Gate.shares_without.2 ⟨?_, ?_⟩) fun j => holds (-c i, j)) hx
          (by simp [real])
        · exact ((h.mul (σ (-c i))).add ((neutral.mul (σ (-c i) * -c i)).add (pad (-c i)).1)).congr (by ring) fun _ => rfl
        · simp [unit, (pad _).2]
      · refine holds_join (c := fun γ => σ γ - if γ = -c i then σ γ else 0) ?_ fun γ => (holds (γ, i)).rewrite (hy γ) ?_
        · simp [Finset.sum_sub_distrib, sum_summands drawn]
        · simp only [unit, (pad γ).2]
          split_ifs with hγ
          · simp [hγ]
          · have : c i + γ ≠ 0 := fun h => hγ (by linear_combination h)
            field)

/-- The sharings of 0, with their share `i` in the place of the secret. -/
@[efficient] def Gate.shifts (Ξ : Gate F ι) (i : ι) : Gate F ι :=
  Ξ.pullback (fun _ _ => 0) (fun _ c j => c j) (fun _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ => rfl) ⊓
    Gate.ofEquations (fun s c (_ : Unit) => c i - s) fun _ _ _ _ _ _ => by ring

theorem Gate.shares_shifts {Ξ : Gate F ι} {i : ι} {s : F} {c : ι → F} : (Ξ.shifts i).Shares s c ↔ Ξ.Shares 0 c ∧ c i = s := by
  simp [shifts, sub_eq_zero]

/-- If no sharing of 0 is 1 at `i`, then share `i` is a fixed multiple of the secret. -/
theorem Gate.share_eq {Ξ : Gate F ι} {i : ι} (rigid : ¬(Ξ.shifts i).Shares 1 (Ξ.shifts i).witness) {one c : ι → F} {s : F}
    (witness : Ξ.Shares 1 one) (h : Ξ.Shares s c) : c i = s * one i :=
  by_contra fun ne => rigid <| shares_witness (s := c i - s * one i)
    (shares_shifts.2 ⟨(h.sub (witness.mul s)).congr (by simp) fun _ => rfl, rfl⟩) (sub_ne_zero.2 ne)

open Classical in
/-- **Either a witness vanishes at `i`, or input `i` is true.** -/
@[efficient] def split (Ξ : Gate F ι) (A : ι → Line F) (i : ι) : gate Ξ A ⊢ gate (Ξ.without {i}) A ⋎ A i :=
  if witness : Ξ.Shares 1 Ξ.witness then
    if free : (Ξ.shifts i).Shares 1 (Ξ.shifts i).witness then
      splitRound Ξ A i (fun j => Ξ.witness j - Ξ.witness i * (Ξ.shifts i).witness j) (Ξ.shifts i).witness
        (Gate.shares_without.2 ⟨by simpa using witness.sub ((Gate.shares_shifts.1 free).1.mul (Ξ.witness i)),
          by simp [(Gate.shares_shifts.1 free).2]⟩) (Gate.shares_shifts.1 free).1 (Gate.shares_shifts.1 free).2 ≫
      inOr (.refl _) (contract F (A i))
    else if unused : Ξ.witness i = 0 then
      relax Ξ _ A (fun s c h => by simp [h, Gate.share_eq free witness h, unused]) ≫ inLeft
    else getInput Ξ A i (Ξ.witness i)⁻¹ (fun s c h => by rw [Gate.share_eq free witness h]; field_simp) ≫ inRight
  else absent _ _ _ fun _ _ h => by_contra fun real => witness (Gate.shares_witness h real)

/-- If each input in `T` implies `Θ`, then either a witness vanishes on `T`, or `Θ` is true. -/
@[efficient] def escape [DecidableEq ι] (Ξ : Gate F ι) (A : ι → Line F) (T : Finset ι) {Θ : Line F} (d : ∀ i : T, A i.1 ⊢ Θ) :
    gate Ξ A ⊢ gate (Ξ.without T) A ⋎ Θ :=
  relax Ξ (Ξ.without ∅) A (by simp) ≫ inLeft ≫ .induct (fun S => gate (Ξ.without S) A ⋎ Θ) T fun S i _ =>
    either (split _ A i.1 ≫ inOr (relax _ _ A (by simp +contextual)) (d i)) inRight

end AnyHardCode
