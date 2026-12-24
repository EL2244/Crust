import BlockCiphers.SchemeSecurity.HintProblem.DealerWithHelpers

/-! Suppose that the dealer's sharing is affine and its generator is pseudorandom given the helpers. With the first
seed at the secret word, the keys look uniform and independent of the shares (`hide_first`). With the second, the
keys of this word's literals decode from the shares, and the others look uniform (`hide_second`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Kdm
namespace HDealer
variable {lam E s s₀ t : ℕ} {ε : ℝ} {D : Type} [Fintype D] {S : HDealer lam E D}

variable (S) in
def Lin : Prop := ∀ σ c, ∃ (L : (S.g.Word → F2) →ₗ[F2] S.g.U → F2) (k : S.g.U → F2), ∀ Ψ, S.sh.deal σ Ψ c = L Ψ + k
variable (S) in
def Sec (s : ℕ) (ε : ℝ) : Prop := (law fun p : S.Ω × Key lam => S.y p.1 p.2) ≈[s, ε]
  law fun p : (S.Ω × Key lam) × (S.J → F2) => ((S.P p.1.1 p.1.2, p.2) : S.Y)

theorem local_shares (lin : S.Lin) (ht : (S.π + 2) ^ 3 * 5 ≤ t) (σ : S.J × Fin E → S.sh.Coin) (a : S.Maps)
    (g : S.J → F2 × V S.π → F2 → F2 × V S.π) (hg : ∀ j b, IsAffine fun m => g j m b) :
    LocalCirc (fun y : S.Y => shares σ a fun j => g j (y.2 j, y.1 j)) t := by
  refine .pi fun c => .pi fun i => .pi fun u => localCirc_F2.2 ?_
  obtain ⟨L, k, e⟩ := lin (σ i) c
  have d₁ : DegLE (fun (m : F2 × V S.π) z => value (fun j => g j m) (a.1 z) z i) 3 := by
    refine degLE_pi.2 fun z => ?_
    unfold value
    split_ifs
    · exact (S.code.deg i.2).comp_affine (f := fun m : F2 × V S.π => ((g i.1 m (a.1 z).2.1, (a.1 z).1), (a.1 z).2.2 i.1))
        (((hg _ _).prodMk (.const _)).prodMk (.const _))
    · exact DegLE.const _
  have d₂ := degLE_pi.1 ((d₁.linearMap L).add (DegLE.const k)) u
  have c₁ := d₂.hasCirc.comp_proj (f := fun y : S.Y => (y.2 i.1, y.1 i.1)) (by fun_prop)
  refine (c₁.congr fun y => ?_).mono (le_trans (le_of_eq ?_) ht)
  · simp only [shares, e]
    rfl
  · simp [len_prod, len_fun, add_comm, add_assoc, add_left_comm]

theorem local_view₀ (lin : S.Lin) (ht : (S.π + 2) ^ 3 * 5 ≤ t) (ω : S.Coins) (b : F2) (y₁ : S.Y) :
    LocalCirc (fun y₀ => ω.view b y₀ y₁) t := by
  have one : 1 ≤ t := le_trans (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) ht
  refine (local_shares lin ht _ _ (fun j m c => (ω.masks (fun _ => m.1) y₁.2 j c, if c = ω.χ then m.2 else y₁.1 j))
    fun j c => ?_).prodMk (IsShift.localCirc (.pi fun j => ?_) |>.mono one)
  · refine ((IsAffine.of_F2 fun x => ω.masks (fun _ => x) y₁.2 j c).comp IsAffine.id.fst).prodMk ?_
    split_ifs
    exacts [IsAffine.id.snd, .const _]
  · exact (IsShift.of_F2 fun c => ω.keys (fun _ => c) j).comp
      ((IsShift.apply (δ := fun _ => F2) j).comp IsShift.id.snd)

theorem local_view₁ (lin : S.Lin) (ht : (S.π + 2) ^ 3 * 5 ≤ t) (ω : S.Coins) (b : F2) (y₀ : S.Y) :
    LocalCirc (fun y₁ => ω.view b y₀ y₁) t := by
  refine (local_shares lin ht _ _ (fun j m c => (ω.masks y₀.2 (fun _ => m.1) j c, if c = ω.χ then y₀.1 j else m.2))
    fun j c => ?_).prodMk (IsProj.const _).localCirc
  refine ((IsAffine.of_F2 fun x => ω.masks y₀.2 (fun _ => x) j c).comp IsAffine.id.fst).prodMk ?_
  split_ifs
  exacts [.const _, IsAffine.id.snd]

theorem replace {β : Type} [Bits β] {get : S.Coins → (S.Ω × Key lam) × (S.J → F2)} {set} (part : IsPart get set)
    (h : S.Sec s₀ ε) (hs : s + (2 * s + 1) * t ≤ s₀) {Φ : S.Coins → S.Y → β} (free : ∀ ω a, Φ (set ω a) = Φ ω)
    (hΦ : ∀ ω, LocalCirc (Φ ω) t) : (law fun ω => Φ ω (S.y (get ω).1.1 (get ω).1.2)) ≈[s, ε]
      law fun ω => Φ ω (S.P (get ω).1.1 (get ω).1.2, (get ω).2) :=
  part.indist fun ω => by
    simp only [free, part.get_set]
    rw [law_fst fun k : S.Ω × Key lam => Φ ω (S.y k.1 k.2)]
    have := Indist.map_local h (hΦ ω) hs
    rw [law_map, law_map] at this
    exact this

theorem seed_zero (ω : S.Coins) (r : S.J → Fin E → F2) : ω.seed 0 r = (ω.Λ₀, ω.χ, r) := by
  simp [Coins.seed]

theorem seed_one (ω : S.Coins) (r : S.J → Fin E → F2) : ω.seed 1 r = (ω.Λ₁, ω.χ + 1, r) := by
  simp [Coins.seed]

/-- When z satisfies the literal, the shares at the cells of z decode to the sum of the selected mask and the
bit of the generator. -/
theorem dec_shares (σ : S.J × Fin E → S.sh.Coin) (a : S.Maps) (v : S.J → F2 → F2 × V S.π) {z : S.g.Word} {j : S.J}
    (hj : On z j) : (S.code.dec fun e => ∑ θ, ∑ u, S.g.basic z u * shares σ a v (θ, S.g.restr z θ) (j, e) u) =
      (v j (a.1 z).2.1).1 + S.f (a.1 z).1 (v j (a.1 z).2.1).2 := by
  simp only [shares, S.sh.opens _ _ (S.g.pow_le (value_mem v a _))]
  simp only [value, ite_eq_left hj]
  exact S.code.dec_enc _

/-- When the second string is uniform, so is the family of the two masks of all bits. -/
theorem law_masks (ω : S.Coins) (γ₀ : S.J → F2) :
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

theorem law_first : (law fun ω : S.Coins => ((((ω.σ, ω.o₁, ω.Λ₁), ω.o₀), ω.masks ω.y₀.2 ω.γ), ω.a₀, ω.X)) =
    unif (((((S.J × Fin E → S.sh.Coin) × S.Ω × Key lam) × S.Ω) × (S.J → F2 → F2)) × S.Maps × S.g.Word) := by
  have word : IsPart Coins.X fun (ω : S.Coins) X => { ω with X := X } := {}
  have seeds : IsPart (fun ω : S.Coins => (((ω.Λ₀, ω.χ, ω.r) : S.Seed), ω.a)) fun ω p =>
      { ω with Λ₀ := p.1.1, χ := p.1.2.1, r := p.1.2.2, a := p.2 } := {}
  have masks : IsPart (fun ω : S.Coins => (((ω.σ, ω.o₁, ω.Λ₁), ω.o₀), fun j => (ω.t j, ω.key j, ω.γ j))) fun ω p =>
      { ω with σ := p.1.1.1, o₁ := p.1.1.2.1, Λ₁ := p.1.1.2.2, o₀ := p.1.2, t := fun j => (p.2 j).1,
               key := fun j => (p.2 j).2.1, γ := fun j => (p.2 j).2.2 } := {}
  have pinned : (law fun ω : S.Coins => (ω.a₀, ω.X)) = unif (S.Maps × S.g.Word) :=
    seeds.law_pair word.law_get (fun _ _ => rfl) fun ω => by
      simp only [Coins.a₀, seed_zero]
      exact law_pin _ rfl
  refine masks.law_pair pinned (fun _ _ => ?_) fun ω => ?_
  · simp only [Coins.a₀, seed_zero]
  · exact law_pair_unif law_id fun ξ : ((S.J × Fin E → S.sh.Coin) × S.Ω × Key lam) × S.Ω =>
      law_masks ω (S.y ξ.2 ω.Λ₀).2

/-- Given all seeds, the generator seed and the select bit at a random word are close to uniform. -/
theorem close_seed (long : 3 * lam ≤ Fintype.card S.g.Lt) :
    Close (1 / 2 ^ lam) (law fun p : S.Maps × S.g.Word => (p.1, (p.1.1 p.2).2.1, (p.1.1 p.2).1))
      (unif (S.Maps × F2 × Key lam)) := by
  classical
  refine close_value (fun z z' h => ?_) (AddMonoidHom.mk' (fun y : S.Seed => (y.2.1, y.1)) fun _ _ => rfl)
    (fun y => ⟨(y.2, y.1, 0), rfl⟩) (by positivity) ?_
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    exact ⟨_, S.g.coord_mem l, hl⟩
  · simpa using two_mul_two_pow_le long

theorem hide_first (lin : S.Lin) (ht : (S.π + 2) ^ 3 * 5 ≤ t) (h : S.Sec s₀ ε) (hs : s + (2 * s + 1) * t ≤ s₀)
    (small : 1 / 2 ^ lam ≤ ε) (long : 3 * lam ≤ Fintype.card S.g.Lt) :
    ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (N' : Ξ → S.Shares),
      (law fun ω : S.Coins => ω.view 0 ω.y₀ ω.y₁) ≈[s, 3 * ε]
        law fun p : Ξ × (S.J → F2) => (N' p.1, p.2) := by
  have one : 1 ≤ t := le_trans (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) ht
  let A : Type := (S.J × Fin E → S.sh.Coin) × S.Ω × Key lam
  let Ξ : Type := (A × S.Ω) × (S.J → F2 → F2)
  let W : Type := (A × (S.J → F2 → F2)) × S.Maps × F2
  let Sh (ξ : W) (p : S.J → V S.π) : S.Shares :=
    shares ξ.1.1.1 ξ.2.1 fun j b => (ξ.1.2 j b, if b = ξ.2.2 then p j else S.P ξ.1.1.2.1 ξ.1.1.2.2 j)
  let Φ (ξ : W) (y : S.Y) : S.Shares × (S.J → F2) := (Sh ξ y.1, (fun j => ξ.1.2 j ξ.2.2) + y.2)
  let Ψ (ξ : Ξ) (q : S.Maps × F2 × Key lam) := Φ ((ξ.1.1, ξ.2), q.1, q.2.1) (S.y ξ.1.2 q.2.2)
  refine ⟨W × S.Ω × Key lam, inferInstance, inferInstance, fun ξ => Sh ξ.1 (S.P ξ.2.1 ξ.2.2), ?_⟩
  have second : IsPart (fun ω : S.Coins => ((ω.o₁, ω.Λ₁), ω.γ))
      fun ω p => { ω with o₁ := p.1.1, Λ₁ := p.1.2, γ := p.2 } := {}
  have replaced : (law fun ω : S.Coins => ω.view 0 ω.y₀ ω.y₁) ≈[s, ε]
      law fun ω : S.Coins => ω.view 0 ω.y₀ (S.P ω.o₁ ω.Λ₁, ω.γ) :=
    replace second h hs (Φ := fun ω => ω.view 0 ω.y₀) (fun _ _ => rfl) fun ω => local_view₁ lin ht ω 0 _
  have form : (law fun ω : S.Coins => ω.view 0 ω.y₀ (S.P ω.o₁ ω.Λ₁, ω.γ)) =
      law fun p : Ξ × S.Maps × S.g.Word => Ψ p.1 (p.2.1, (p.2.1.1 p.2.2).2.1, (p.2.1.1 p.2.2).1) := by
    rw [← law_comp law_first]
    refine law_congr fun ω => Prod.ext ?_ (funext fun j => ?_)
    · simp only [Ψ, Φ, Sh, Coins.view, Coins.a₀, pin_self S.g.one_mem rfl, seed_zero]
      rfl
    simp only [Ψ, Φ, Coins.view, Coins.keys, Coins.masks, Coins.a₀, pin_self S.g.one_mem rfl, seed_zero,
      Pi.add_apply, ite_true, Coins.y₀]
    split_ifs
    exacts [(CharTwo.add_cancel_right ..).symm, rfl]
  let e : W × S.Ω × Key lam ≃ Ξ × S.Maps × F2 × Key lam :=
    ⟨fun p => (((p.1.1.1, p.2.1), p.1.1.2), p.1.2.1, p.1.2.2, p.2.2),
      fun q => (((q.1.1.1, q.1.2), q.2.1, q.2.2.1), q.1.1.2, q.2.2.2), fun _ => rfl, fun _ => rfl⟩
  have extracted : Close (1 / 2 ^ lam)
      (law fun p : Ξ × S.Maps × S.g.Word => Ψ p.1 (p.2.1, (p.2.1.1 p.2.2).2.1, (p.2.1.1 p.2.2).1))
      (law fun p : W × S.Ω × Key lam => Φ p.1 (S.y p.2.1 p.2.2)) := by
    have r := law_equiv e fun q : Ξ × S.Maps × F2 × Key lam => Ψ q.1 q.2
    rw [show (law fun p : W × S.Ω × Key lam => Φ p.1 (S.y p.2.1 p.2.2)) = _ from r, law_prod, law_prod]
    exact Close.bind _ fun ξ => (close_seed long).map (Ψ ξ)
  have hidden : (law fun p : W × S.Ω × Key lam => Φ p.1 (S.y p.2.1 p.2.2)) ≈[s, ε]
      law fun p : W × (S.Ω × Key lam) × (S.J → F2) => (Sh p.1 (S.P p.2.1.1 p.2.1.2), p.2.2) := by
    refine Indist.law_prod fun ξ => ?_
    have circ : LocalCirc (Φ ξ) t := by
      refine (local_shares lin ht _ _ (fun j m b => (ξ.1.2 j b, if b = ξ.2.2 then m.2 else S.P ξ.1.1.2.1 ξ.1.1.2.2 j))
        fun j c => (IsAffine.const _).prodMk ?_).prodMk ((IsShift.const_add _ IsShift.id.snd).localCirc.mono one)
      split_ifs
      exacts [IsAffine.id.snd, .const _]
    have := Indist.map_local h circ hs
    rw [law_map, law_map] at this
    refine (this.trans (.of_eq ?_)).mono le_rfl (add_zero _).le
    exact law_comp_snd (e := fun (_ : S.Ω × Key lam) (u : S.J → F2) => (fun j => ξ.1.2 j ξ.2.2) + u)
      (fun _ => law_add_left _) fun p : (S.Ω × Key lam) × (S.J → F2) => (Sh ξ (S.P p.1.1 p.1.2), p.2)
  rw [form] at replaced
  rw [← law_equiv (Equiv.prodAssoc ..).symm
    fun p : (W × S.Ω × Key lam) × (S.J → F2) => (Sh p.1.1 (S.P p.1.2.1 p.1.2.2), p.2)]
  exact ((replaced.trans extracted.indist).trans hidden).mono le_rfl (by linarith)

theorem hide_second (lin : S.Lin) (ht : (S.π + 2) ^ 3 * 5 ≤ t) (h : S.Sec s₀ ε) (hs : s + (2 * s + 1) * t ≤ s₀) :
    ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (z : Ξ → S.g.Word) (N' : Ξ → S.Shares),
      (law fun ω : S.Coins => ω.view 1 ω.y₀ ω.y₁) ≈[s, ε]
        law fun p : Ξ × (S.J → F2) => (N' p.1, fun j => if On (z p.1) j then S.code.dec fun e =>
          ∑ θ, ∑ u, S.g.basic (z p.1) u * N' p.1 (θ, S.g.restr (z p.1) θ) (j, e) u else p.2 j) := by
  refine ⟨S.Coins, inferInstance, inferInstance, Coins.X, fun ω => (ω.view 1 (S.P ω.o₀ ω.Λ₀, ω.γ) ω.y₁).1, ?_⟩
  have first : IsPart (fun ω : S.Coins => ((ω.o₀, ω.Λ₀), ω.γ))
      fun ω p => { ω with o₀ := p.1.1, Λ₀ := p.1.2, γ := p.2 } := {}
  have replaced : (law fun ω : S.Coins => ω.view 1 ω.y₀ ω.y₁) ≈[s, ε]
      law fun ω : S.Coins => ω.view 1 (S.P ω.o₀ ω.Λ₀, ω.γ) ω.y₁ :=
    replace first h hs (Φ := fun ω y => ω.view 1 y ω.y₁) (fun _ _ => rfl) fun ω => local_view₀ lin ht ω 1 _
  let e (p : S.Coins × (S.J → F2)) : S.Coins × (S.J → F2) :=
    ({ p.1 with γ := fun j => if On p.1.X j then p.1.γ j else p.1.t j p.1.χ + p.2 j },
      fun j => if On p.1.X j then p.2 j else p.1.t j p.1.χ + p.1.γ j)
  have inv : Function.Involutive e := fun ⟨ω, u⟩ => by
    refine Prod.ext (congrArg (fun γ => { ω with γ := γ }) (funext fun j => ?_)) (funext fun j => ?_) <;>
      simp only [e] <;> split_ifs <;> simp only [CharTwo.add_cancel_left]
  convert replaced using 1
  rw [← law_comp (law_fst_of_bijective inv.bijective)]
  refine law_congr fun ⟨ω, u⟩ => ?_
  have same : (e (ω, u)).1.both (S.P ω.o₀ ω.Λ₀, (e (ω, u)).1.γ) ω.y₁ = ω.both (S.P ω.o₀ ω.Λ₀, ω.γ) ω.y₁ := by
    funext j b
    simp only [e, Coins.both, Coins.masks]
    split_ifs <;> rfl
  refine Prod.ext (congrArg (shares _ _) same.symm) (funext fun j => ?_)
  by_cases hj : On ω.X j
  · simp only [Coins.view, ite_eq_left hj, dec_shares _ _ _ hj, pin_self S.g.one_mem rfl, seed_one]
    simp [e, Coins.keys, Coins.masks, Coins.both, Coins.y₁, y, eq_true hj, CharTwo.add_cancel_right]
  · simp [e, Coins.view, Coins.keys, hj, CharTwo.add_cancel_left]

end HDealer
end Pke.Kdm
