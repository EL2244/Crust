import Foundations.Prob.Indist
import Foundations.Prob.Triangular

/-! Pseudorandom maps, key replacement, key derivation and triangular hiding. -/

noncomputable section

namespace Pke

variable {α β Ξ Ω : Type} [Bits α] [Bits β] {s s' t : ℕ} {ε δ : ℝ}

/-- The output of `G` on a uniform key is indistinguishable from uniform. When the output is a truth table,
this is the notion of a PRF. -/
def Pseudorandom {K : Type} [Finite K] [Nonempty K] [Finite α] [Nonempty α] (s : ℕ) (ε : ℝ) (G : K → α) : Prop :=
  law G ≈[s, ε] unif α

section One
variable {K : Type} [Finite K] [Nonempty K] [Finite α] [Nonempty α] [Finite β] [Nonempty β] {G : K → α}

theorem Pseudorandom.mono (h : Pseudorandom s ε G) (hs : s' ≤ s) (he : ε ≤ δ) : Pseudorandom s' δ G :=
  Indist.mono h hs he
theorem Pseudorandom.of_law_eq (h : law G = unif α) : Pseudorandom s 0 G := Indist.of_eq h
theorem Pseudorandom.id : Pseudorandom s 0 fun a : α => a := .of_law_eq law_id
/-- Pseudorandomness is kept when the key is a uniformly distributed function of coins. -/
theorem Pseudorandom.comp_key [Finite Ω] [Nonempty Ω] (h : Pseudorandom s ε G) {f : Ω → K} (hf : law f = unif K) :
    Pseudorandom s ε fun ω => G (f ω) := by
  rwa [Pseudorandom, law_comp hf]
/-- Pseudorandomness is kept by a shift that preserves the uniform law. -/
theorem Pseudorandom.map_shift (h : Pseudorandom s ε G) {f : α → β} (hf : IsShift f) (hu : law f = unif β) :
    Pseudorandom s ε fun k => f (G k) := by
  simpa [Pseudorandom, hu] using Indist.map_shift h hf
theorem Pseudorandom.map_proj (h : Pseudorandom s ε G) {f : α → β} (hf : IsProj f) (hu : law f = unif β) :
    Pseudorandom s ε fun k => f (G k) := h.map_shift hf.isShift hu
theorem Pseudorandom.add_const [AddCommGroup α] [LinearBits α] (h : Pseudorandom s ε G) (c : α) :
    Pseudorandom s ε fun k => G k + c := h.map_shift (f := (· + c)) (by fun_prop) (law_add_right c)
theorem Pseudorandom.const_add [AddCommGroup α] [LinearBits α] (h : Pseudorandom s ε G) (c : α) :
    Pseudorandom s ε fun k => c + G k := h.map_shift (f := (c + ·)) (by fun_prop) (law_add_left c)
/-- Pads: the values of a pseudorandom table at distinct addresses are pseudorandom. -/
theorem Pseudorandom.restrict {A B : Type} [Finite A] [Finite B] {G : K → A → α} (h : Pseudorandom s ε G) {e : B → A}
    (he : Function.Injective e) : Pseudorandom s ε fun k b => G k (e b) :=
  h.map_proj (f := fun g b => g (e b)) (by fun_prop) (law_restrict he)
theorem Pseudorandom.curry {A B : Type} [Finite A] [Finite B] {G : K → A × B → α} (h : Pseudorandom s ε G) :
    Pseudorandom s ε fun k a b => G k (a, b) :=
  h.map_proj (f := fun y a b => y (a, b)) (by fun_prop) (law_bijective (Equiv.curry ..).bijective)
theorem Pseudorandom.uncurry {A B : Type} [Finite A] [Finite B] {G : K → A → B → α} (h : Pseudorandom s ε G) :
    Pseudorandom s ε fun k (p : A × B) => G k p.1 p.2 :=
  h.map_proj (f := fun y (p : A × B) => y p.1 p.2) (by fun_prop) (law_bijective (Equiv.curry ..).symm.bijective)
/-- Outputs that are pseudorandom when grouped by owner are pseudorandom ungrouped. -/
theorem Pseudorandom.of_fibers {A B : Type} [Finite A] [Finite B] (own : B → A) {G : K → ∀ a, {b // own b = a} → α}
    (h : Pseudorandom s ε G) : Pseudorandom s ε fun k b => G k (own b) ⟨b, rfl⟩ :=
  h.map_proj (f := fun y b => y (own b) ⟨b, rfl⟩) (by fun_prop)
    (law_bijective (Equiv.piCongrFiberwise (f := own) (γ₁ := fun _ => α) fun _ => .refl _).symm.bijective)
/-- Pads may take the place of uniform coins. -/
theorem Pseudorandom.coins {γ : Type} [Bits γ] (h : Pseudorandom s ε G) {X : α → γ} (hX : LocalCirc X t)
    (hs : s' + (2 * s' + 1) * t ≤ s) : (law fun k => X (G k)) ≈[s', ε] law X := Indist.map_local h hX hs
theorem Pseudorandom.coins_circ {γ : Type} [Bits γ] (h : Pseudorandom s ε G) {X : α → γ} (hX : HasCirc X t)
    (hs : s' + t ≤ s) : (law fun k => X (G k)) ≈[s', ε] law X := Indist.map h hX hs
/-- Key derivation: a pseudorandom map keyed by a pseudorandom output. -/
theorem Pseudorandom.derive (h : Pseudorandom s ε G) {H : α → β} (hH : Pseudorandom s' δ H) (hc : LocalCirc H t)
    (hs : s' + (2 * s' + 1) * t ≤ s) : Pseudorandom s' (ε + δ) fun k => H (G k) :=
  (h.coins hc hs).trans hH
/-- A pair of pseudorandom pieces, the second pseudorandom for every key of the first. -/
theorem Pseudorandom.pair [Finite Ω] [Nonempty Ω] (h : Pseudorandom s ε G) {Y : K → Ω → β}
    (hY : ∀ k, Pseudorandom s δ (Y k)) : Pseudorandom s (ε + δ) fun p : K × Ω => (G p.1, Y p.1 p.2) := by
  rw [Pseudorandom, law_prod, unif_prod]
  exact Indist.pair (unif K) (f := fun k => law (Y k)) h hY
/-- Additional coins or secrets that stay hidden do not affect pseudorandomness. -/
theorem Pseudorandom.mix [Finite Ω] [Nonempty Ω] {Y : Ω → K → α} (h : ∀ ω, Pseudorandom s ε (Y ω)) :
    Pseudorandom s ε fun p : Ω × K => Y p.1 p.2 := by
  rw [Pseudorandom, law_prod, ← Law.bind_const (unif Ω) (unif α)]
  exact Indist.bind _ h
omit [Finite β] [Nonempty β] in
/-- A string taken from the coins may replace the output of a generator, provided the view is a shift of
that output and has no other dependence on the seed or the string. -/
theorem IsPart.replace [Finite Ω] [Nonempty Ω] {get : Ω → K × α} {set : Ω → K × α → Ω} (part : IsPart get set)
    (h : Pseudorandom s ε G) {Φ : Ω → α → β} (free : ∀ ω a, Φ (set ω a) = Φ ω)
    (hΦ : ∀ ω, IsShift (Φ ω)) : (law fun ω => Φ ω (G (get ω).1)) ≈[s, ε] law fun ω => Φ ω (get ω).2 :=
  part.indist fun ω => by
    simp only [free, part.get_set]
    rw [law_fst fun k => Φ ω (G k), law_snd (Φ ω)]
    exact Indist.map_shift h (hΦ ω)
end One

section Family
variable {ι : Type} [Fintype ι] {K K' A : ι → Type} [∀ i, Finite (K i)] [∀ i, Nonempty (K i)] [∀ i, Finite (K' i)]
  [∀ i, Nonempty (K' i)] [∀ i, Bits (A i)]

/-- Triangular replacement. Suppose post `i` is a function of key `i` and the keys of smaller rank, and is
indistinguishable from `Y i` given those smaller keys. Then the posts jointly are indistinguishable from
independent samples of the `Y i`. -/
theorem Indist.triangular [DecidableEq ι] (rk : ι → ℕ) {P : (∀ i, K i) → ∀ i, A i} {Y : ∀ i, K' i → A i} {e : ι → ℝ}
    (hdep : ∀ i k k', k i = k' i → (∀ j, rk j < rk i → k j = k' j) → P k i = P k' i)
    (h : ∀ i k, (law fun c => P (Function.update k i c) i) ≈[s, e i] law (Y i)) :
    law P ≈[s, ∑ i, e i] law fun (k : ∀ i, K' i) i => Y i (k i) :=
  fun D hD => abs_ex_triangular_sub_le rk _ hdep fun i k w =>
    h i k (fun a => D (Function.update w i a)) (hD.comp_proj (by fun_prop))

/-- Independent coordinates: if the laws agree in each coordinate, then the joint laws agree. -/
theorem Indist.pi {X : ∀ i, K i → A i} {Y : ∀ i, K' i → A i} {e : ι → ℝ} (h : ∀ i, law (X i) ≈[s, e i] law (Y i)) :
    (law fun (k : ∀ i, K i) i => X i (k i)) ≈[s, ∑ i, e i] law fun (k : ∀ i, K' i) i => Y i (k i) := by
  classical
  exact Indist.triangular (fun _ => 0) (fun i k k' h _ => by simp [h]) fun i k => by simpa using h i

variable [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] {G : ∀ i, K i → A i}

theorem Pseudorandom.pi (h : ∀ i, Pseudorandom s ε (G i)) :
    Pseudorandom s (Fintype.card ι * ε) fun (k : ∀ i, K i) i => G i (k i) := by
  simpa [Pseudorandom] using Indist.pi (Y := fun i (a : A i) => a) h
/-- Simultaneous replacement of a family of independent keys (for advice use `Indist.bind` or
`Indist.law_prod`). -/
theorem replace_keys (h : ∀ i, Pseudorandom s ε (G i)) {Φ : (∀ i, A i) → β} (hΦ : LocalCirc Φ t)
    (hs : s' + (2 * s' + 1) * t ≤ s) :
    (law fun k : ∀ i, K i => Φ fun i => G i (k i)) ≈[s', Fintype.card ι * ε] law Φ :=
  (Pseudorandom.pi h).coins hΦ hs

/-- Hybrid pads: ideal at the indices in `T`, real at the others. -/
def hybridPads (G : ∀ i, K i → A i) (T : ι → Prop) [DecidablePred T] (k : ∀ i, K i) (f : ∀ i, A i) : ∀ i, A i :=
  fun i => if T i then f i else G i (k i)

/-- A single hybrid step, where the keys indexed in `T'` outside `T` enter only through their pads. -/
theorem replace_on (h : ∀ i, Pseudorandom s ε (G i)) {T T' : ι → Prop} [DecidablePred T] [DecidablePred T']
    (hT : ∀ i, T i → T' i) {Φ : (∀ i, K i) → (∀ i, A i) → β} (hΦ : ∀ k, LocalCirc (Φ k) t)
    (hfree : ∀ k k', (∀ i, ¬(T' i ∧ ¬T i) → k i = k' i) → Φ k = Φ k') (hs : s' + (2 * s' + 1) * t ≤ s) :
    (law fun p : (∀ i, K i) × ∀ i, A i => Φ p.1 (hybridPads G T p.1 p.2)) ≈[s', Fintype.card ι * ε]
      law fun p : (∀ i, K i) × ∀ i, A i => Φ p.1 (hybridPads G T' p.1 p.2) := by
  -- draw keys and ideal pads afresh on the set D of replaced indices, treating the first samples as advice
  let D : ι → Prop := fun i => T' i ∧ ¬T i
  let Ψ (k : ∀ i, K i) (f y : ∀ i, A i) : β := Φ k fun i => if D i then y i else hybridPads G T k f i
  have real : (law fun p : (∀ i, K i) × ∀ i, A i => Φ p.1 (hybridPads G T p.1 p.2)) =
      (unif _).bind fun f => (unif _).bind fun k => law fun k' : ∀ i, K i => Ψ k f fun i => G i (k' i) := by
    rw [law_prod']
    refine Law.bind_congr _ fun f => ?_
    rw [← law_comp (law_piecewise D), law_prod]
    refine Law.bind_congr _ fun k => law_congr fun k' => ?_
    rw [hfree _ k fun i hi => ite_eq_right hi]
    refine congrArg (Φ k) (funext fun i => ?_)
    by_cases hi : D i
    · simp [hybridPads, hi, hi.2]
    · simp [hybridPads, hi]
  have ideal : (law fun p : (∀ i, K i) × ∀ i, A i => Φ p.1 (hybridPads G T' p.1 p.2)) =
      (unif _).bind fun f => (unif _).bind fun k => law (Ψ k f) := by
    rw [law_prod, Law.bind_comm]
    refine Law.bind_congr _ fun k => ?_
    rw [← law_comp (law_piecewise D), law_prod]
    refine Law.bind_congr _ fun f => law_congr fun y => congrArg (Φ k) (funext fun i => ?_)
    have := hT i
    by_cases h1 : T i <;> by_cases h2 : T' i <;> simp_all [hybridPads, D]
  rw [real, ideal]
  refine Indist.bind _ fun f => Indist.bind _ fun k => replace_keys h (fun j => ?_) hs
  exact (hΦ k j).comp_proj
    (f := fun (y : ∀ i, A i) i => if D i then y i else hybridPads G T k f i) (by fun_prop)

/-- Triangular hiding: post `i` is a function of key `i` and the keys of smaller rank, and is pseudorandom
given those smaller keys. -/
theorem Pseudorandom.triangular [DecidableEq ι] (rk : ι → ℕ) {P : (∀ i, K i) → ∀ i, A i} {e : ι → ℝ}
    (hdep : ∀ i k k', k i = k' i → (∀ j, rk j < rk i → k j = k' j) → P k i = P k' i)
    (h : ∀ i k, Pseudorandom s (e i) fun c => P (Function.update k i c) i) : Pseudorandom s (∑ i, e i) P :=
  Indist.triangular rk (Y := fun i (a : A i) => a) hdep h
/-- Triangular hiding for pads: each post is a pad under its own key plus an arbitrary function of the keys
of smaller rank. -/
theorem Pseudorandom.triangular_pad [∀ i, AddCommGroup (A i)] [∀ i, LinearBits (A i)] (rk : ι → ℕ) {e : ι → ℝ}
    (h : ∀ i, Pseudorandom s (e i) (G i)) {g : (∀ i, K i) → ∀ i, A i}
    (hdep : ∀ i k k', (∀ j, rk j < rk i → k j = k' j) → g k i = g k' i) :
    Pseudorandom s (∑ i, e i) fun (k : ∀ i, K i) i => G i (k i) + g k i := by
  classical
  refine .triangular rk (fun i k k' h1 h2 => by rw [h1, hdep i k k' h2]) fun i k => ?_
  have same (c) : g (Function.update k i c) i = g k i :=
    hdep i _ _ fun j hj => Function.update_of_ne (by rintro rfl; exact hj.false) ..
  simpa [same] using (h i).add_const (g k i)
end Family

section Posts
variable {ι K Ad Post : Type} [Fintype ι] [Finite K] [Nonempty K] [Finite Ad] [Finite Post]

/-- Each post is an entry of its owner's table plus a function of the keys ranked below that owner, and no
two posts of the same owner share an address. -/
theorem Pseudorandom.posts [AddCommGroup α] [LinearBits α] [Finite α] {F : ι → K → Ad → α} {e : ι → ℝ}
    (h : ∀ i, Pseudorandom s (e i) (F i)) (rk : ι → ℕ) (own : Post → ι) {ad : Post → Ad}
    (hinj : Function.Injective fun p => (own p, ad p)) {g : (ι → K) → Post → α}
    (hdep : ∀ p k k', (∀ j, rk j < rk (own p) → k j = k' j) → g k p = g k' p) :
    Pseudorandom s (∑ i, e i) fun (k : ι → K) p => g k p + F (own p) (k (own p)) (ad p) := by
  -- collect the posts of each owner
  have grouped := Pseudorandom.triangular_pad (A := fun i => {p // own p = i} → α) rk
    (G := fun i k p => F i k (ad p.1)) (g := fun k _ p => g k p.1)
    (fun i => (h i).restrict fun p p' e => Subtype.ext (hinj (Prod.ext (p.2.trans p'.2.symm) e)))
    fun _ _ _ hk => funext fun p => hdep _ _ _ fun j hj => hk j (p.2 ▸ hj)
  simpa only [add_comm (g _ _), Pi.add_apply] using grouped.of_fibers own

/-- The special case in which all keys share a single table of bits. -/
theorem Pseudorandom.triangular_posts {F : K → Ad → F2} (h : Pseudorandom (s + 1) ε F) (rk : ι → ℕ) (own : Post → ι)
    (ad : Post → Ad) (hinj : Function.Injective fun p => (own p, ad p)) {g : (ι → K) → Post → F2}
    (hdep : ∀ p k k', (∀ j, rk j < rk (own p) → k j = k' j) → g k p = g k' p) :
    Pseudorandom s (Fintype.card ι * ε) fun (k : ι → K) p => F (k (own p)) (ad p) + g k p := by
  simpa [add_comm] using Pseudorandom.posts (fun _ => h.mono s.le_succ le_rfl) rk own hinj hdep
end Posts

/-- If the view is a shift in each single pad, the keys can be replaced one at a time. -/
theorem replace_each {I K P : Type} [Fintype I] [DecidableEq I] [Finite K] [Nonempty K] [Finite P] [Nonempty P] [Bits P]
    {pad : K → P} (h : Pseudorandom s ε pad) {Φ : (I → P) → β}
    (hΦ : ∀ T a, IsShift fun τ => Φ (Function.update T a τ)) :
    (law fun k : I → K => Φ fun a => pad (k a)) ≈[s, Fintype.card I * ε] law Φ := by
  let H (U : Finset I) : Law β := law fun p : (I → K) × (I → P) => Φ fun a => if a ∈ U then pad (p.1 a) else p.2 a
  have step (a : I) (U : Finset I) (ha : a ∉ U) : H (insert a U) ≈[s, ε] H U := by
    let T (p : (I → K) × (I → P)) : I → P := fun a => if a ∈ U then pad (p.1 a) else p.2 a
    have := Indist.shift_advice h (Φ := fun p τ => Φ (Function.update (T p) a τ)) fun p => hΦ _ a
    convert this using 1
    · rw [show H (insert a U) = _ from (law_comp (isPart_update a).fst.law_set _).symm]
      refine law_congr fun q => congrArg Φ (funext fun b => ?_)
      by_cases hb : b = a
      · subst hb; simp
      · simp [T, hb]
    · rw [show H U = _ from (law_comp (isPart_update a).snd.law_set _).symm]
      refine law_congr fun q => congrArg Φ (funext fun b => ?_)
      by_cases hb : b = a
      · subst hb; simp [ha]
      · simp [T, hb]
  have := Indist.chain_insert 0 (fun a U ha _ => step a U ha) Finset.univ
  simp only [H, Finset.mem_univ, ite_true, Finset.notMem_empty, ite_false, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at this
  rwa [law_fst fun k : I → K => Φ fun a => pad (k a), law_snd Φ] at this

end Pke
