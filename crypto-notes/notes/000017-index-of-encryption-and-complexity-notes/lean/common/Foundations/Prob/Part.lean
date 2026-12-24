import Foundations.Prob.Uniform

/-! Reading and resampling parts of the coins: coordinates of a uniform family, and families with planted strings. -/

noncomputable section

namespace Pke

variable {Ω A Ξ α : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite Ξ] [Nonempty Ξ]

/-- The getter `get` and the setter `set` describe a part of the coins. -/
structure IsPart (get : Ω → A) (set : Ω → A → Ω) : Prop where
  get_set : ∀ ω a, get (set ω a) = a := by intros; rfl
  set_get : ∀ ω, set ω (get ω) = ω := by intros; rfl
  set_set : ∀ ω a b, set (set ω a) b = set ω b := by intros; rfl

namespace IsPart
variable {get : Ω → A} {set : Ω → A → Ω} (h : IsPart get set)
include h

omit [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite Ξ] [Nonempty Ξ] in
/-- A part of the first component is a part of the pair. -/
theorem fst : IsPart (fun p : Ω × Ξ => get p.1) fun p a => (set p.1 a, p.2) :=
  ⟨fun _ _ => h.get_set .., fun _ => by rw [h.set_get], fun _ _ _ => by rw [h.set_set]⟩

omit [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite Ξ] [Nonempty Ξ] in
/-- A part of the second component is a part of the pair. -/
theorem snd : IsPart (fun p : Ξ × Ω => get p.2) fun p a => (p.1, set p.2 a) :=
  ⟨fun _ _ => h.get_set .., fun _ => by rw [h.set_get], fun _ _ _ => by rw [h.set_set]⟩

theorem law_eq (X : Ω → α) :
    law X = (unif Ω).bind fun ω => law fun a => X (set ω a) := by
  have swap : Function.Involutive fun p : Ω × A => (set p.1 p.2, get p.1) := fun p => by
    simp only [h.get_set, h.set_get, h.set_set]
  rw [← law_comp (law_fst_of_bijective swap.bijective) X, law_prod]

/-- Any part of uniform coins has the uniform law. -/
theorem law_get : law get = unif A := by
  simp only [h.law_eq get, h.get_set, law_id, Law.bind_const]

/-- Resampling a part leaves the coins uniform. -/
theorem law_set : (law fun p : Ω × A => set p.1 p.2) = unif Ω := (law_prod _).trans (h.law_eq fun ω => ω).symm

/-- The law of `X` is unchanged when a part of the first component is resampled along with the second component. -/
theorem law_prod_eq (X : Ω × Ξ → α) :
    law X = (unif Ω).bind fun ω => law fun p : A × Ξ => X (set ω p.1, p.2) := by
  rw [law_prod']
  simp only [h.law_eq fun ω => X (ω, _), law_prod' fun p : A × Ξ => X (set _ p.1, p.2)]
  exact Law.bind_comm ..

/-- If, for every value of the remaining coins, an event has probability at most `ε` over a part, then its
probability is at most `ε`. -/
theorem pr_le {E : Ω → Prop} {ε : ℝ} (H : ∀ ω, ((unif A).pr fun a => E (set ω a)) ≤ ε) : (unif Ω).pr E ≤ ε := by
  rw [← law_id, h.law_eq]
  exact ((unif Ω).ex_mono H).trans_eq (Law.ex_const ..)

theorem law_congr {X Y : Ω → α}
    (H : ∀ ω, (law fun a => X (set ω a)) = law fun a => Y (set ω a)) : law X = law Y := by
  rw [h.law_eq X, h.law_eq Y, funext H]

/-- Let `X` be uniform and not depend on the part, and let `Y` be uniform over the part whatever the other coins
are. Then the pair is uniform. -/
theorem law_pair {β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] {X : Ω → α} {Y : Ω → β}
    (hX : law X = unif α) (free : ∀ ω a, X (set ω a) = X ω) (hY : ∀ ω, (law fun a => Y (set ω a)) = unif β) :
    (law fun ω => (Y ω, X ω)) = unif (β × α) := by
  rw [h.law_eq, ← law_prod fun p : Ω × A => (Y (set p.1 p.2), X (set p.1 p.2))]
  simp only [free]
  exact (law_comp (law_pair_unif hX hY) Prod.swap).trans (law_bijective Prod.swap_bijective)

end IsPart

/-! ## Coordinates of a family -/

theorem isPart_update {ι : Type} [DecidableEq ι] {K : ι → Type} (i : ι) :
    IsPart (fun k : ∀ i, K i => k i) fun k => Function.update k i := ⟨by simp, by simp, by simp⟩

theorem isPart_extend {I J B : Type} {e : I → J} (h : Function.Injective e) :
    IsPart (fun (f : J → B) i => f (e i)) fun f g => Function.extend e g f := by
  refine ⟨fun f g => funext (h.extend_apply g f), fun f => funext fun j => ?_, fun f g g' => funext fun j => ?_⟩ <;>
    by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    exact h.extend_apply ..
  · exact Function.extend_apply' _ _ _ hj
  · obtain ⟨i, rfl⟩ := hj
    simp only [h.extend_apply]
  · simp only [Function.extend_apply' _ _ _ hj]

section Coordinates
variable {ι κ : Type} [Finite ι] [Finite κ] {K : ι → Type} [∀ i, Finite (K i)] [∀ i, Nonempty (K i)]

/-- Each coordinate of a uniform family has the uniform law. -/
theorem law_apply (i : ι) : (law fun k : ∀ i, K i => k i) = unif (K i) :=
  open Classical in (isPart_update i).law_get

/-- A uniform family stays uniform when one coordinate is drawn afresh. -/
theorem law_update [DecidableEq ι] (i : ι) :
    (law fun p : (∀ i, K i) × K i => Function.update p.1 i p.2) = unif (∀ i, K i) := (isPart_update i).law_set

/-- An experiment is unchanged when one coordinate of its coins is drawn afresh. -/
theorem unif_bind_update [DecidableEq ι] (a : ι) (f : (∀ i, K i) → Law α) :
    (unif (∀ i, K i)).bind f =
      (unif (∀ i, K i)).bind fun k => (unif (K a)).bind fun c => f (Function.update k a c) := by
  conv_lhs => rw [← law_update a, law_prod]
  rfl

/-- A uniform family stays uniform when the coordinates in `T` are drawn afresh. -/
theorem law_piecewise (T : ι → Prop) [DecidablePred T] :
    (law fun p : (∀ i, K i) × ∀ i, K i => fun i => if T i then p.2 i else p.1 i) = unif (∀ i, K i) := by
  refine law_fst_of_bijective (e := fun p : (∀ i, K i) × ∀ i, K i =>
    (fun i => if T i then p.2 i else p.1 i, fun i => if T i then p.1 i else p.2 i))
    (Function.Involutive.bijective fun p => ?_)
  ext i <;> by_cases hi : T i <;> simp [hi]

/-- The restriction of a uniform family along an injection is uniform. -/
theorem law_restrict {e : κ → ι} (h : Function.Injective e) :
    (law fun f : ι → Ω => fun j => f (e j)) = unif (κ → Ω) := (isPart_extend h).law_get

/-- A uniform family stays uniform when its coordinates in the range of an injection are drawn afresh. -/
theorem law_extend {e : κ → ι} (h : Function.Injective e) :
    (law fun p : (ι → Ω) × (κ → Ω) => Function.extend e p.2 p.1) = unif (ι → Ω) := (isPart_extend h).law_set

/-- Resampling on the range of an injection, with additional coins: those of `D` are revealed, those of `C` are not. -/
theorem law_extend_prod {I J A C D : Type} [Finite I] [Finite J] [Finite A] [Nonempty A] [Finite C] [Nonempty C]
    [Finite D] [Nonempty D] {ε : I → J} (h : Function.Injective ε) :
    (law fun p : ((J → A) × C) × (I → A) × D => (Function.extend ε p.2.1 p.1.1, p.2.2)) = unif ((J → A) × D) :=
  calc (law fun p : ((J → A) × C) × (I → A) × D => (Function.extend ε p.2.1 p.1.1, p.2.2))
      = law fun p : (J → A) × (I → A) × D => (Function.extend ε p.2.1 p.1, p.2.2) :=
        law_comp (law_pair_unif (law_fst (Ξ := C) fun x : J → A => x) fun _ => law_id (Ω := (I → A) × D))
          fun p : (J → A) × (I → A) × D => (Function.extend ε p.2.1 p.1, p.2.2)
    _ = law fun p : ((J → A) × (I → A)) × D => (Function.extend ε p.1.2 p.1.1, p.2) :=
        (law_equiv (Equiv.prodAssoc _ _ _) _).symm
    _ = unif ((J → A) × D) := law_pair_unif (law_extend h) fun _ => law_id

/-- The restriction of a uniform family along an injection is uniform also when the injection depends on the
family, provided the values read determine it. -/
theorem law_restrict_dep {e : (ι → Ω) → κ → ι}
    (inj : ∀ c, Function.Injective (e c)) (h : ∀ c c', c ∘ e c = c' ∘ e c' → e c = e c') :
    (law fun c : ι → Ω => c ∘ e c) = unif (κ → Ω) := by
  refine (law_snd (Ξ := κ → Ω) _).symm.trans (law_fst_of_bijective
    (e := fun p : (κ → Ω) × (ι → Ω) => (p.2 ∘ e p.2, Function.extend (e p.2) p.1 p.2))
    (Finite.injective_iff_bijective.1 fun ⟨g, c⟩ ⟨g', c'⟩ E => ?_))
  obtain ⟨h1, h2⟩ : c ∘ e c = c' ∘ e c' ∧ Function.extend (e c) g c = Function.extend (e c') g' c' := Prod.mk.inj E
  have same := h c c' h1
  rw [← same] at h1 h2
  refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
  · simpa only [(inj c).extend_apply] using congrFun h2 (e c j)
  · by_cases hi : ∃ j, e c j = i
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun h1 j
    · simpa only [Function.extend_apply' _ _ _ hi] using congrFun h2 i

end Coordinates

/-! ## Families with planted strings -/

variable {N L Ky : Type} [DecidableEq L]

/-- The family that equals `G a` at each position `(a, x a)` and agrees with `Z` at all other positions. -/
def plant (G : N → Ky) (x : N → L) (Z : N × L → Ky) : N × L → Ky :=
  fun p => if p.2 = x p.1 then G p.1 else Z p

theorem isPart_plant (x : N → L) : IsPart (fun (Y : N × L → Ky) a => Y (a, x a)) fun Y G => plant G x Y := by
  refine ⟨fun Y G => funext fun a => by simp [plant], fun Y => funext fun p => ?_, fun Y G G' => funext fun p => ?_⟩
  · by_cases h : p.2 = x p.1
    · simp [plant, ← h]
    · simp [plant, h]
  · by_cases h : p.2 = x p.1 <;> simp [plant, h]

variable [Finite N] [Finite L] [Finite Ky] [Nonempty Ky]

/-- A uniform family, jointly with a function of its strings at the positions `(a, x a)`, is a mixture of planted
families, the planted strings `G` being the selected ones. -/
theorem law_replant (x : N → L) (t : (N → Ky) → α) :
    (law fun Y : N × L → Ky => (t fun a => Y (a, x a), Y)) =
      law fun p : (N → Ky) × (N × L → Ky) => (t p.1, plant p.1 x p.2) := by
  rw [(isPart_plant x).law_eq, law_prod']
  simp only [(isPart_plant x).get_set]

theorem law_plant (x : N → L) :
    (law fun p : (N → Ky) × (N × L → Ky) => plant p.1 x p.2) = unif (N × L → Ky) :=
  (law_comp_congr (law_replant x fun _ => ()) Prod.snd).symm

/-- Planting uniform strings yields a uniform family. -/
theorem law_plant_unif {G : Ξ → N → Ky} (hG : law G = unif (N → Ky)) (x : N → L) :
    ((unif Ξ).bind fun ξ => law fun r : Ω × (N × L → Ky) => (r.1, plant (G ξ) x r.2)) = unif (Ω × (N × L → Ky)) := by
  simp only [law_prod (Ξ := Ω)]
  rw [Law.bind_comm, unif_prod]
  refine Law.bind_congr _ fun ω => ?_
  conv_rhs => rw [← law_plant x, law_map, law_prod, ← hG, law_bind]

end Pke
