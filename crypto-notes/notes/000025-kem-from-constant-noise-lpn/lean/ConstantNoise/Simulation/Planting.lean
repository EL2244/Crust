import ConstantNoise.Simulation.Ends
import ConstantNoise.Simulation.Guesses
import ConstantNoise.Simulation.SecretSets

/-!
# The real game inside the intermediate one

Change the oracle of the intermediate game so that the hidden secrets hash to the values that were drawn. The new oracle
is still uniform. So with it, the keys and challenges of the intermediate game are those of the real game.
-/

noncomputable section
namespace ConstantNoise
open Function Parameters
variable {I : Type} [Finite I] {U c C B : ℕ} {μ : Law Hash}

/-- Let the fresh bits `z` lead to the values `d`, with `K` and `rnd` in their places in Slow. -/
def Hash.withChallenges (H : Hash) (h : I → Str 256) (z : I → Str 512) (d : I → Drawn) (K : I → SharedKey)
    (rnd : I → Str 256) : Hash :=
  H |>.program (fun p : I × Fin 12463056 => .coin (d p.1).1.σ (rnd p.1) p.2) (fun p => (d p.1).2.2.2 p.2)
    |>.program (fun p : I × Fin 64 => .secret (d p.1).1.σ (rnd p.1) p.2) (fun p => (d p.1).2.2.1 p.2)
    |>.withSlows (fun t => messageInput (h t) (d t).1.salt (messageOf (d t).2.1)) (fun t => ((d t).1.r₀, K t, rnd t, (d t).1.r₁))
    |>.withEnds (fun t => messageInput (h t) (d t).1.salt (messageOf (d t).2.1)) 8 (fun t => (d t).1.τ)
    |>.program (fun t => .message (h t) (z t)) fun t => ((d t).1.salt, (d t).2.1)

/-- For each secret set of each key, the first `C` integers of the stream from which it is read. -/
abbrev SetStreams (U C : ℕ) : Type := Fin U × Fin L → Fin C → Str 32

/-- Let the secret keys lead to these seeds and streams. -/
def Hash.withKeys (H : Hash) (sk seedx : Fin U → Str 512) (seedA : Fin U → Str 256) (streams : SetStreams U C) : Hash :=
  H |>.program (fun p => .set (seedx p.1) p.2) streams |>.program (fun ν => .seeds (sk ν)) fun ν => (seedx ν, seedA ν)

/-- The paper's oracle O'. -/
def World.plant (W : World U c) (s : Hidden U c) (K : Fin U × Fin c → SharedKey) (streams : SetStreams U C) : Hash :=
  (W.H.withChallenges (fun t => W.h t.1) s.z W.drawn K s.rnd).withKeys s.sk s.seedx W.seedA streams

/-- The uses that are changed. -/
def World.Changed (W : World U c) (s : Hidden U c) (u : Use) : Prop :=
  s.Contains u ∨ ∃ t i, u = .chain (W.H.stepInput (W.ξ t, i) (lastStep i))

/-- With the oracle `G` and the secrets `s`, the scheme derives the values of `W`, and the shared keys `K`. -/
structure World.Planted (W : World U c) (s : Hidden U c) (K : Fin U × Fin c → SharedKey) (G : Hash) : Prop where
  differs : G.DiffersOnly W.H (W.Changed s)
  seeds : ∀ ν, seeds G (s.sk ν) = (s.seedx ν, W.seedA ν)
  sets : ∀ ν j, readSet (G.output (.set (s.seedx ν) j)) = W.x ν j
  message : ∀ t, G.get (.message (W.h t.1) (s.z t)) = ((W.header t).salt, (W.drawn t).2.1)
  tag : ∀ t, tag G (W.ξ t) = (W.header t).τ
  slow : ∀ t, slowParts G (W.ξ t) = ((W.header t).r₀, K t, s.rnd t, (W.header t).r₁)
  secrets : ∀ t, senderSecrets G (W.header t).σ (s.rnd t) = (W.drawn t).2.2.1
  coins : ∀ t, senderCoins G (W.header t).σ (s.rnd t) = (W.drawn t).2.2.2

theorem chainEnd_program {β : Type} [Format β] (H : Hash) {u : I → Use} (v : I → β) (no : ∀ i x, u i ≠ .chain x) (ξ i) :
    chainEnd (H.program u v) ξ i = chainEnd H ξ i :=
  Hash.DiffersOnly.chainEnd (S := fun u => ∀ x, u ≠ .chain x) (.program .refl no fun i x e => absurd e (no i x))
    fun x h => absurd rfl (h x)

theorem tag_program {β : Type} [Format β] (H : Hash) {u : I → Use} (v : I → β) (no : ∀ i x, u i ≠ .chain x) (ξ) :
    tag (H.program u v) ξ = tag H ξ := by simp only [tag, chainEnd_program H v no]

theorem slowParts_program {β : Type} [Format β] (H : Hash) {u : I → Use} (v : I → β) (no : ∀ i x, u i ≠ .chain x) (ξ) :
    slowParts (H.program u v) ξ = slowParts H ξ := by simp only [slowParts, slow, chainEnd_program H v no]

/-- If no secret and no salt is repeated, then the changed inputs are distinct, and no change undoes another. -/
theorem World.planted (W : World U c) {s : Hidden U c} (K : Fin U × Fin c → SharedKey)
    {streams : SetStreams U C} (yields : Yields streams W.x) (distinct : s.Distinct)
    (salts : Injective fun t => (W.header t).salt) : W.Planted s K (W.plant s K streams) := by
  obtain ⟨sk, seedx, z, rnd⟩ := distinct
  have inputs : Injective W.ξ := fun t t' e => salts (messageInput_inj.1 e).2.1
  have ends (x) (h : W.Changed s (.chain x)) : ∃ i, x.IsLast i :=
    let ⟨t, i, e⟩ := h.resolve_left id
    ⟨i, _, _, Use.chain.inj e⟩
  unfold plant Hash.withKeys Hash.withChallenges
  refine ⟨?differs, fun ν => ?seeds, fun ν j => yields ν j _ ?sets, fun t => ?message, fun t => ?tag, fun t => ?slow,
    fun t => funext fun r => ?secrets, fun t => funext fun i => ?coins⟩
  case differs =>
    unfold Hash.withSlows
    iterate 3 refine .program ?_ (fun _ => .inl (by exact ⟨_, rfl⟩)) (by simp)
    iterate 2 refine .withEnds _ _ _ ?_ (by simp) ends fun t => .inr (by exact ⟨t, _, rfl⟩)
    iterate 2 refine .program ?_ (fun _ => .inl (by exact ⟨_, rfl⟩)) (by simp)
    exact .refl
  case seeds =>
    rw [seeds_eq]
    exact Hash.get_program (u := fun ν => .seeds (s.sk ν)) _ (fun _ _ e => sk (Use.seeds.inj e)) _ ν
  case sets =>
    rw [Hash.output_program _ _ (by simp)]
    exact Hash.get_program (u := fun p : Fin U × Fin L => .set (s.seedx p.1) p.2) _
      (fun _ _ e => Prod.ext (seedx (Use.set.inj e).1) (Use.set.inj e).2) _ (ν, j)
  case message =>
    rw [Hash.get, Hash.output_program _ _ (by simp), Hash.output_program _ _ (by simp)]
    exact Hash.get_program (u := fun t : Fin U × Fin c => .message (W.h t.1) (s.z t)) _ (fun _ _ e => z (Use.message.inj e).2) _ t
  case tag =>
    iterate 3 rw [tag_program _ _ (by simp)]
    exact tag_withTags _ inputs _ t
  case slow =>
    iterate 3 rw [slowParts_program _ _ (by simp)]
    rw [slowParts_withTags]
    exact slowParts_withSlows _ inputs _ t
  case secrets =>
    rw [senderSecrets_eq, Hash.withSlows, Hash.withEnds, Hash.withEnds]
    dsimp only [Hash.get]
    iterate 5 rw [Hash.output_program _ _ (by simp only [ne_eq, reduceCtorEq, not_false_eq_true, implies_true])]
    exact Hash.get_program (u := fun p : _ × Fin 64 => .secret (W.drawn p.1).1.σ (s.rnd p.1) p.2) _
      (fun _ _ e => Prod.ext (rnd (Use.secret.inj e).2.1) (Use.secret.inj e).2.2) _ (t, r)
  case coins =>
    rw [senderCoins_eq, Hash.withSlows, Hash.withEnds, Hash.withEnds]
    dsimp only [Hash.get]
    iterate 6 rw [Hash.output_program _ _ (by simp only [ne_eq, reduceCtorEq, not_false_eq_true, implies_true])]
    exact Hash.get_program (u := fun p : _ × Fin 12463056 => .coin (W.drawn p.1).1.σ (s.rnd p.1) p.2) _
      (fun _ _ e => Prod.ext (rnd (Use.coin.inj e).2.1) (Use.coin.inj e).2.2) _ (t, i)

/-! ## The new oracle is uniform -/

theorem law_of_inverse {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] (f : α → β) (g : β → α)
    (left : ∀ a, g (f a) = a := by intros; rfl) (right : ∀ b, f (g b) = b := by intros; rfl) : law f = unif β :=
  law_bijective (Equiv.bijective ⟨f, g, left, right⟩)

theorem ex_unif_unif {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] (f : α → β → ℝ) :
    ((unif α).ex fun a => (unif β).ex fun b => f a b) = (unif (α × β)).ex fun p => f p.1 p.2 :=
  (ex_unif_pair fun p => f p.1 p.2).symm

/-- Each value is programmed at an input that depends only on the values programmed on top of it. -/
theorem IsRandom.withChallenges (random : IsRandom μ B) (h : I → Str 256) (z : I → Str 512) :
    Keeps μ fun (v : (I → Drawn) × (I → Str 256)) H => H.withChallenges h z v.1 (fun t => (v.1 t).1.K) v.2 := by
  have layers := (random.program (β := Salt × MessageBytes) (random.fits (by simp)) fun t => .message (h t) (z t)).comp fun a =>
    (random.withEnds (β := Str 384) (fun t => messageInput (h t) (a t).1 (messageOf (a t).2)) 8 (by simp)).comp fun _ =>
    (random.withSlows fun t => messageInput (h t) (a t).1 (messageOf (a t).2)).comp fun s =>
    (random.program (β := Str k) (random.fits (by simp [k_eq]))
      fun p : I × Fin 64 => .secret (reread (s p.1).1) (s p.1).2.2.1 p.2).comp fun _ =>
    random.program (β := Str 1088) (random.fits (by simp)) fun p : I × Fin 12463056 => .coin (reread (s p.1).1) (s p.1).2.2.1 p.2
  have sorted := layers.reindex (V' := (I → Drawn) × (I → Str 256)) <| law_of_inverse
    (fun v => (fun t => ((v.1 t).1.salt, (v.1 t).2.1), fun t => (v.1 t).1.τ,
      fun t => ((v.1 t).1.r₀, (v.1 t).1.K, v.2 t, (v.1 t).1.r₁), fun p => (v.1 p.1).2.2.1 p.2, fun p => (v.1 p.1).2.2.2 p.2))
    fun (a, τ, s, S, coins) => (fun t => (headerOf (a t).1 (τ t) (s t), (a t).2, fun r => S (t, r), fun i => coins (t, i)),
      fun t => (s t).2.2.1)
  exact sorted

theorem withChallenges_differs (H : Hash) (h : I → Str 256) (z d K rnd) :
    (H.withChallenges h z d K rnd).DiffersOnly H (¬ ·.IsPublic) := by
  unfold Hash.withChallenges Hash.withSlows Hash.withEnds
  iterate 5 refine .program ?_ (fun _ => id) (by simp)
  exact .refl

/-- The secret sets that the streams give. -/
def setsOf (streams : SetStreams U C) (ν : Fin U) : SecretSets := fun j => readSet (tape (streams (ν, j)))

theorem Yields.setsOf_eq {streams : SetStreams U C} {x : Fin U → SecretSets} (yields : Yields streams x) : setsOf streams = x :=
  funext₂ fun ν j => yields ν j _ (ofBits_tape _)

/-- All that is planted: the seeds and the streams of the keys, and the values and the strings rnd of the challenges. -/
abbrev PlantedValues (U c C : ℕ) : Type :=
  ((Fin U → Str 512 × Str 256) × SetStreams U C) × (Fin U × Fin c → Drawn) × (Fin U × Fin c → Str 256)

/-- The challenges are planted under the hashes of the public keys, which planting does not change. -/
theorem IsRandom.plant (random : IsRandom μ B) (fits : 32 * C ≤ B) (sk : Fin U → SecretKey) (z : Fin U × Fin c → Str 512) :
    Keeps μ fun (v : PlantedValues U c C) H =>
      (H.withChallenges (fun t => keyHash H (idealKey H (v.1.1 t.1).2 (setsOf v.1.2 t.1))) z v.2.1
        (fun t => (v.2.1 t).1.K) v.2.2).withKeys sk (fun ν => (v.1.1 ν).1) (fun ν => (v.1.1 ν).2) v.1.2 := by
  have keys := (random.program (β := Str 512 × Str 256) (random.fits (by simp)) fun ν => .seeds (sk ν)).comp fun v =>
    random.program (β := Fin C → Str 32) (by simpa [mul_comm] using fits) fun p : Fin U × Fin L => .set (v p.1).1 p.2
  have same (H : Hash) (h d K rnd seedA x) :
      keyHash (H.withChallenges h z d K rnd) (idealKey (H.withChallenges h z d K rnd) seedA x) =
        keyHash H (idealKey H seedA x) := by
    have differs := withChallenges_differs H h z d K rnd
    rw [differs.keyHash fun no => no trivial]
    simp only [idealKey, idealMatrix, differs.matrixA (seedA := seedA) fun _ no => no trivial]
  have both := keys.comp fun v => Keeps.adaptive (fun h => random.withChallenges h z)
    (fun H t => keyHash H (idealKey H (v.1 t.1).2 (setsOf v.2 t.1))) fun h w H => by simp only [same]
  simpa only [Hash.withKeys] using both

def Drawn.withKey (d : Drawn) (K : SharedKey) : Drawn := ((d.1.salt, d.1.τ, d.1.r₀, d.1.r₁, K), d.2)

/-- The choices of the intermediate game are, in another order, those of the real or the random game together with the
planted values. In the real game the string K of the world goes into Slow. In the random game it is the uniform string,
and the string `other` goes into Slow. -/
def regroupChoices (real : Bool) :
    SetStreams U C × (Fin U → Str 256) × (Fin U × Fin c → Drawn) × Hidden U c × (Fin U × Fin c → SharedKey) ≃
      (Fin U → SecretKey) × (Fin U → Fin c → Str 512) × (Fin U → Fin c → SharedKey) × PlantedValues U c C where
  toFun := fun (streams, seedA, drawn, s, other) =>
    (s.sk, fun ν t => s.z (ν, t), fun ν t => if real then other (ν, t) else (drawn (ν, t)).1.K,
      (fun ν => (s.seedx ν, seedA ν), streams), fun t => (drawn t).withKey (if real then (drawn t).1.K else other t), s.rnd)
  invFun := fun (sk, z, random, (seeds, streams), drawn, rnd) =>
    (streams, fun ν => (seeds ν).2, fun t => (drawn t).withKey (if real then (drawn t).1.K else random t.1 t.2),
      (sk, fun ν => (seeds ν).1, fun t => z t.1 t.2, rnd), fun t => if real then random t.1 t.2 else (drawn t).1.K)
  left_inv _ := by cases real <;> rfl
  right_inv _ := by cases real <;> rfl

/-- **The real and the random game can be sampled from a world.** -/
theorem IsRandom.ex_plant (random : IsRandom μ B) (fits : 32 * C ≤ B) (real : Bool)
    (φ : Hash → (Fin U → SecretKey) → (Fin U → Fin c → Str 512) → (Fin U → Fin c → SharedKey) → ℝ) :
    (μ.ex fun H => (unif _).ex fun sk => (unif _).ex fun z => (unif _).ex fun random => φ H sk z random) =
      (unif (SetStreams U C)).ex fun streams => (worlds c μ (setsOf streams)).ex fun W =>
        (unif (Hidden U c)).ex fun s => (unif (Fin U × Fin c → SharedKey)).ex fun other =>
          φ (W.plant s (fun t => if real then (W.header t).K else other t) streams) s.sk (fun ν t => s.z (ν, t))
            fun ν t => if real then other (ν, t) else (W.header (ν, t)).K := by
  simp only [Law.ex_comm μ]
  rw [Law.ex_congr _ fun sk => Law.ex_congr _ fun z : Fin U → Fin c → Str 512 => Law.ex_congr _ fun r =>
    random.plant fits sk (fun t => z t.1 t.2) fun H => φ H sk z r]
  simp only [worlds, Law.ex_bind, Law.ex_map, Law.ex_comm μ]
  simp only [ex_unif_unif]
  -- Both sides are now means over one tuple.
  refine (ex_unif_equiv (regroupChoices real) _).symm.trans ?_
  refine Law.ex_congr _ fun ⟨streams, seedA, drawn, s, other⟩ => ?_
  simp only [regroupChoices, Equiv.coe_fn_mk, Drawn.withKey, World.plant, Hash.withKeys, Hash.withChallenges, World.h, World.pk,
    World.header, Header.σ, Header.r₀, Header.salt, Header.τ, Header.r₁, Header.K]

end ConstantNoise
