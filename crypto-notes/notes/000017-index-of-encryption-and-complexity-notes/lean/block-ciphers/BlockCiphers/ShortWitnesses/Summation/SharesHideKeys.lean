import BlockCiphers.ShortWitnesses.Summation.DistributionOfShares

/-! If the seed at the dealer's random word is the first seed, then all keys look uniform given the shares
(`hide_first`). If it is the second, then the keys of the literals that the word satisfies are decoded from the
shares, and the other keys look uniform (`hide_second`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Kdm

namespace Dealer

variable {lam E s : ℕ} {ε : ℝ} {D : Type} [Fintype D] {S : Dealer lam E D}

/-- Among the masks, the shares with index (j, e) depend only on those of j. -/
private theorem isShift_shares (σ : S.J × Fin E → S.sh.Coin) (a : S.Maps) (f : S.J → F2 → F2 → F2) :
    IsShift fun γ : S.J → F2 => shares σ a fun j => f j (γ j) :=
  .pi fun c => .pi fun i =>
    (IsShift.of_F2 fun b => shares σ a (fun j => f j b) c i).comp (IsShift.apply (δ := fun _ => F2) i.1)

private theorem isShift_view₀ (ω : S.Coins) (b : F2) (γ₁ : S.J → F2) : IsShift fun γ₀ => ω.view b γ₀ γ₁ :=
  (isShift_shares _ _ fun j c => ω.masks (fun _ => c) γ₁ j).prodMk <| .pi fun j =>
    (IsShift.of_F2 fun c => ω.keys (fun _ => c) j).comp (IsShift.apply (δ := fun _ => F2) j)

private theorem isShift_view₁ (ω : S.Coins) (b : F2) (γ₀ : S.J → F2) : IsShift fun γ₁ => ω.view b γ₀ γ₁ :=
  (isShift_shares _ _ fun j c => ω.masks γ₀ (fun _ => c) j).prodMk (.const _)

private theorem seed_zero (ω : S.Coins) (r : S.J → Fin E → F2) : ω.seed 0 r = (ω.Λ₀, ω.χ, r) := by
  simp [Coins.seed]

private theorem seed_one (ω : S.Coins) (r : S.J → Fin E → F2) : ω.seed 1 r = (ω.Λ₁, ω.χ + 1, r) := by
  simp [Coins.seed]

/-- When z satisfies the literal, the shares at the cells of z decode to the sum of the selected mask and the
bit of the generator. -/
private theorem dec_shares (σ : S.J × Fin E → S.sh.Coin) (a : S.Maps) (v : S.J → F2 → F2) {z : S.g.Word} {j : S.J}
    (hj : On z j) : ((S.code j).dec fun e => ∑ θ, ∑ u, S.g.basic z u * shares σ a v (θ, S.g.restr z θ) (j, e) u) =
      v j (a.1 z).2.1 + S.G (a.1 z).1 j := by
  simp only [shares, S.sh.opens _ _ (S.g.pow_le (value_mem v a _))]
  simp only [value, ite_eq_left hj]
  exact (S.code j).dec_enc _

/-- When the second string is uniform, so is the family of the two masks of all bits. -/
private theorem law_masks (ω : S.Coins) (γ₀ : S.J → F2) :
    (law fun c : S.J → (F2 → F2) × F2 × F2 => Coins.masks
      { ω with t := fun j => (c j).1, key := fun j => (c j).2.1 } γ₀ fun j => (c j).2.2) = unif (S.J → F2 → F2) := by
  refine law_pi_unif (X := fun j (c : (F2 → F2) × F2 × F2) b =>
    if On ω.X j then c.2.1 + (if b = ω.χ then γ₀ j else c.2.2) else c.1 b) fun j => ?_
  have bij : ∀ χ g : F2, Function.Bijective fun (c : F2 × F2) b => c.1 + if b = χ then g else c.2 := by decide
  by_cases hj : On ω.X j
  · simp only [ite_eq_left hj]
    exact (law_snd _).trans (law_bijective (bij ω.χ (γ₀ j)))
  · simp only [ite_eq_right hj]
    exact law_fst fun t => t

/-- The sharing coins, the masks, the seeds and the word are uniform and mutually independent. -/
private theorem law_first : (law fun ω : S.Coins => ((ω.σ, ω.masks (S.G ω.Λ₀) ω.γ), ω.a₀, ω.X)) =
    unif (((S.J × Fin E → S.sh.Coin) × (S.J → F2 → F2)) × S.Maps × S.g.Word) := by
  have word : IsPart Coins.X fun (ω : S.Coins) X => { ω with X := X } := {}
  have seeds : IsPart (fun ω : S.Coins => (((ω.Λ₀, ω.χ, ω.r) : S.Seed), ω.a)) fun ω p =>
      { ω with Λ₀ := p.1.1, χ := p.1.2.1, r := p.1.2.2, a := p.2 } := {}
  have masks : IsPart (fun ω : S.Coins => (ω.σ, fun j => (ω.t j, ω.key j, ω.γ j))) fun ω p =>
      { ω with σ := p.1, t := fun j => (p.2 j).1, key := fun j => (p.2 j).2.1, γ := fun j => (p.2 j).2.2 } := {}
  have pinned : (law fun ω : S.Coins => (ω.a₀, ω.X)) = unif (S.Maps × S.g.Word) :=
    seeds.law_pair word.law_get (fun _ _ => rfl) fun ω => by
      simp only [Coins.a₀, seed_zero]
      exact law_pin _ rfl
  refine masks.law_pair pinned (fun _ _ => ?_) fun ω => ?_
  · simp only [Coins.a₀, seed_zero]
  · exact law_pair_unif law_id fun _ => law_masks ω (S.G ω.Λ₀)

/-- Given all seeds, the generator seed and the select bit at a random word are close to uniform. -/
private theorem close_seed (long : 3 * lam ≤ Fintype.card S.g.Lt) :
    Close (1 / 2 ^ lam) (law fun p : S.Maps × S.g.Word => (p.1, (p.1.1 p.2).2.1, (p.1.1 p.2).1))
      (unif (S.Maps × F2 × Key lam)) := by
  classical
  refine close_value (fun z z' h => ?_) (AddMonoidHom.mk' (fun y : S.Seed => (y.2.1, y.1)) fun _ _ => rfl)
    (fun y => ⟨(y.2, y.1, 0), rfl⟩) (by positivity) ?_
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    exact ⟨_, S.g.coord_mem l, hl⟩
  · simpa using two_mul_two_pow_le long

theorem hide_first (h : Pseudorandom s ε S.G) (small : 1 / 2 ^ lam ≤ ε) (long : 3 * lam ≤ Fintype.card S.g.Lt) :
    ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (N' : Ξ → S.Shares),
      (law fun ω : S.Coins => ω.view 0 (S.G ω.Λ₀) (S.G ω.Λ₁)) ≈[s, 3 * ε]
        law fun p : Ξ × (S.J → F2) => (N' p.1, p.2) := by
  let Ξ : Type := (S.J × Fin E → S.sh.Coin) × (S.J → F2 → F2)
  -- shares and keys as a function of coins, masks, seeds, a select bit and the generator output
  let Φ (ξ : (Ξ × S.Maps) × F2) (γ : S.J → F2) : S.Shares × (S.J → F2) :=
    (shares ξ.1.1.1 ξ.1.2 ξ.1.1.2, (fun j => ξ.1.1.2 j ξ.2) + γ)
  let Ψ (ξ : Ξ) (q : S.Maps × F2 × Key lam) := Φ ((ξ, q.1), q.2.1) (S.G q.2.2)
  refine ⟨(Ξ × S.Maps) × F2, inferInstance, inferInstance, fun ξ => (Φ ξ 0).1, ?_⟩
  have second : IsPart (fun ω : S.Coins => (ω.Λ₁, ω.γ)) fun ω p => { ω with Λ₁ := p.1, γ := p.2 } := {}
  have replaced : (law fun ω : S.Coins => ω.view 0 (S.G ω.Λ₀) (S.G ω.Λ₁)) ≈[s, ε]
      law fun ω : S.Coins => ω.view 0 (S.G ω.Λ₀) ω.γ :=
    second.replace h (Φ := fun ω => ω.view 0 (S.G ω.Λ₀))
      (fun _ _ => rfl) fun ω => isShift_view₁ ω 0 _
  have form : (law fun ω : S.Coins => ω.view 0 (S.G ω.Λ₀) ω.γ) =
      law fun p : Ξ × S.Maps × S.g.Word => Ψ p.1 (p.2.1, (p.2.1.1 p.2.2).2.1, (p.2.1.1 p.2.2).1) := by
    rw [← law_comp law_first]
    refine law_congr fun ω => Prod.ext rfl (funext fun j => ?_)
    simp only [Ψ, Φ, Coins.view, Coins.keys, Coins.masks, Coins.a₀, pin_self S.g.one_mem rfl, seed_zero,
      Pi.add_apply, ite_true]
    split_ifs
    exacts [(CharTwo.add_cancel_right ..).symm, rfl]
  have extracted : Close (1 / 2 ^ lam)
      (law fun p : Ξ × S.Maps × S.g.Word => Ψ p.1 (p.2.1, (p.2.1.1 p.2.2).2.1, (p.2.1.1 p.2.2).1))
      (law fun p : ((Ξ × S.Maps) × F2) × Key lam => Φ p.1 (S.G p.2)) := by
    rw [← law_equiv ((Equiv.prodAssoc ..).trans (Equiv.prodAssoc ..)).symm
      fun p : ((Ξ × S.Maps) × F2) × Key lam => Φ p.1 (S.G p.2), law_prod, law_prod]
    exact Close.bind _ fun ξ => (close_seed long).map (Ψ ξ)
  have hidden : (law fun p : ((Ξ × S.Maps) × F2) × Key lam => Φ p.1 (S.G p.2)) ≈[s, ε]
      law fun p : ((Ξ × S.Maps) × F2) × (S.J → F2) => ((Φ p.1 0).1, p.2) :=
    Indist.law_prod fun ξ => Indist.map_shift (f := fun k => ((Φ ξ 0).1, k))
      (h.const_add fun j => ξ.1.1.2 j ξ.2) ((IsShift.const _).prodMk .id)
  rw [form] at replaced
  exact ((replaced.trans extracted.indist).trans hidden).mono le_rfl (by linarith)

theorem hide_second (h : Pseudorandom s ε S.G) :
    ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (z : Ξ → S.g.Word) (N' : Ξ → S.Shares),
      (law fun ω : S.Coins => ω.view 1 (S.G ω.Λ₀) (S.G ω.Λ₁)) ≈[s, ε]
        law fun p : Ξ × (S.J → F2) => (N' p.1, fun j => if On (z p.1) j then (S.code j).dec fun e =>
          ∑ θ, ∑ u, S.g.basic (z p.1) u * N' p.1 (θ, S.g.restr (z p.1) θ) (j, e) u else p.2 j) := by
  refine ⟨S.Coins, inferInstance, inferInstance, Coins.X, fun ω => (ω.view 1 ω.γ (S.G ω.Λ₁)).1, ?_⟩
  have first : IsPart (fun ω : S.Coins => (ω.Λ₀, ω.γ)) fun ω p => { ω with Λ₀ := p.1, γ := p.2 } := {}
  have replaced : (law fun ω : S.Coins => ω.view 1 (S.G ω.Λ₀) (S.G ω.Λ₁)) ≈[s, ε]
      law fun ω : S.Coins => ω.view 1 ω.γ (S.G ω.Λ₁) :=
    first.replace h (Φ := fun ω γ => ω.view 1 γ (S.G ω.Λ₁))
      (fun _ _ => rfl) fun ω => isShift_view₀ ω 1 _
  -- swap the bits of γ outside X with fresh bits; the latter then serve as the keys
  let e (p : S.Coins × (S.J → F2)) : S.Coins × (S.J → F2) :=
    ({ p.1 with γ := fun j => if On p.1.X j then p.1.γ j else p.1.t j p.1.χ + p.2 j },
      fun j => if On p.1.X j then p.2 j else p.1.t j p.1.χ + p.1.γ j)
  have inv : Function.Involutive e := fun ⟨ω, u⟩ => by
    refine Prod.ext (congrArg (fun γ => { ω with γ := γ }) (funext fun j => ?_)) (funext fun j => ?_) <;>
      simp only [e] <;> split_ifs <;> simp only [CharTwo.add_cancel_left]
  convert replaced using 1
  rw [← law_comp (law_fst_of_bijective inv.bijective)]
  refine law_congr fun ⟨ω, u⟩ => ?_
  have same : (e (ω, u)).1.masks (e (ω, u)).1.γ (S.G ω.Λ₁) = ω.masks ω.γ (S.G ω.Λ₁) := by
    funext j b
    simp only [e, Coins.masks]
    split_ifs <;> rfl
  refine Prod.ext (congrArg (shares _ _) same.symm) (funext fun j => ?_)
  by_cases hj : On ω.X j
  · simp only [Coins.view, ite_eq_left hj, dec_shares _ _ _ hj, pin_self S.g.one_mem rfl, seed_one]
    simp [e, Coins.keys, Coins.masks, eq_true hj, CharTwo.add_cancel_right]
  · simp [e, Coins.view, Coins.keys, hj, CharTwo.add_cancel_left]

end Dealer

end Pke.Kdm
