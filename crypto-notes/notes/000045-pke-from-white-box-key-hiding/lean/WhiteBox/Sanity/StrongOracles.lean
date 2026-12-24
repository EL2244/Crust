import WhiteBox.Background.Indistinguishable
import WhiteBox.Background.Machines
import WhiteBox.Definitions.PublicKey

/-!
# Adversaries with arbitrarily strong oracles

What resists all of them is statistically secure. There are only countably many efficient schemes, so if each falls to some
oracle, then all fall to the same one.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter Function

variable {X Y : ℕ → Type} [∀ t, Coded (X t)] [∀ t, Coded (Y t)] {O : Oracle} {a b m : ℕ → ℕ}

/-! ## Strong oracles -/

/-- Countably many oracles fit into one. -/
theorem Oracle.exists_reducesTo {ι : Type} [Countable ι] (B : ι → Oracle) : ∃ B' : Oracle, ∀ i, (B i).ReducesTo B' := by
  obtain ⟨number, distinct⟩ := exists_injective_nat ι
  let tag (x : ι × BitString) : BitString := encode (number x.1, x.2)
  have tagged : Injective tag := encode_injective.comp (distinct.prodMap injective_id)
  exact ⟨extend tag (uncurry B) fun _ => false, fun i => reducesTo_of_ptime (fun z => encode (number i, z)) (by ptime)
    fun z => (tagged.extend_apply (uncurry B) _ (i, z)).symm⟩

/-- `∀ᶠ B in strongOracles, p B` says that `p` holds for all oracles from which a certain one can be computed. -/
def strongOracles : Filter Oracle :=
  .ofCountableInter {S | ∃ B₀ : Oracle, ∀ B, B₀.ReducesTo B → B ∈ S}
    (fun S countable each => by
      choose B₀ enough using fun s : S => each s.2
      have := countable.to_subtype
      obtain ⟨B₁, above⟩ := Oracle.exists_reducesTo B₀
      exact ⟨B₁, fun B strong s hs => enough ⟨s, hs⟩ B (strong.oTime (above _))⟩)
    fun _ _ ⟨B₀, enough⟩ subset => ⟨B₀, fun B strong => subset (enough B strong)⟩
deriving CountableInterFilter

theorem Oracle.eventually_reducesTo (B₀ : Oracle) : ∀ᶠ B in strongOracles, B₀.ReducesTo B := ⟨B₀, fun _ => id⟩

instance : strongOracles.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨B₀, enough⟩ => ⟨B₀, enough B₀ (.refl B₀)⟩

/-- The best test can be made into an oracle. -/
theorem negligible_statDist_of_strongOracles {μ ν : ∀ t, Law (X t)}
    (h : ∃ᶠ B in strongOracles, LooksLike (Setting.oracles O B).hostile μ ν) : Negligible fun t => statDist (μ t) (ν t) := by
  classical
  obtain ⟨B₀, best⟩ : ∃ B₀ : Oracle, ∀ x : Σ t, X t, B₀ (encode x) = decide ((ν x.1).mass x.2 < (μ x.1).mass x.2) :=
    ⟨_, encode_injective.extend_apply _ fun _ => false⟩
  obtain ⟨B, alike, strong⟩ := (h.and_eventually B₀.eventually_reducesTo).exists
  have ask : Time (ext enc X) (fun x => B₀ (encode x)) (Setting.oracles O B).hostile :=
    ((Time.ask B₀ (PTime.self (α := Σ t, X t)).encode).mono (Power.of_le_of strong)).mono Power.le_join_right
  refine (alike (fun t x => .pure (if B₀ (encode (⟨t, x⟩ : Σ t, X t)) then 1 else 0))
    (.pure (.name _ (fun _ (yes : Bool) => if yes then 1 else 0) ask (by relative)))).of_le (.of_forall fun t => ?_)
  simp [statDist_eq_pr_sub_pr, advantage, best, Law.bind_pure_comp]

/-- Each kind of scheme has three lengths, and countably many candidates for given lengths. If each candidate falls to all
strong oracles, then strong oracles leave none. -/
theorem eventually_no_scheme {Scheme : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Type} {Secure : ∀ a b m, Scheme a b m → Oracle → Prop}
    (lengths : ∀ a b m P B, Secure a b m P B → PolyTime a ∧ PolyTime b ∧ PolyTime m)
    (few : ∀ a b m, {P | ∃ B, Secure a b m P B}.Countable) (broken : ∀ a b m P, ¬∃ᶠ B in strongOracles, Secure a b m P B) :
    ∀ᶠ B in strongOracles, ¬∃ a b m P, Secure a b m P B := by
  have efficient : {a : ℕ → ℕ | PolyTime a}.Countable := countable_polyTime
  filter_upwards [(eventually_countable_ball (efficient.prod (efficient.prod efficient))).2 fun x _ =>
    (eventually_countable_ball (few x.1 x.2.1 x.2.2)).2 fun P _ => not_frequently.1 (broken _ _ _ P)]
  exact fun B none ⟨a, b, m, P, secure⟩ => none (a, b, m) (lengths a b m P B secure) P ⟨B, secure⟩ secure

/-! ## There are countably many efficient schemes -/

theorem countable_efficientWith [∀ t, Nonempty (Y t)] (O : Oracle) : {f : ∀ t, X t → Y t | EfficientWith O f}.Countable :=
  (Set.countable_range fun (M : Machine) t (x : X t) => (M.tree (Y t) t x).run O).mono
    fun _ h => (EfficientWith.exists_tree h).imp fun _ => funext₂

theorem countable_pptWith [∀ t, Nonempty (Y t)] (O : Oracle) : {A : ∀ t, X t → Law (Y t) | PPTWith O A}.Countable := by
  refine (countable_polyTime.biUnion fun (coins : ℕ → ℕ) _ => (countable_efficientWith O).image
    fun (f : ∀ t, X t × Str (coins t) → Y t) t x => law fun ρ => f t (x, ρ)).mono ?_
  exact fun A ⟨coins, f, few, efficient, same⟩ => Set.mem_biUnion few ⟨f, efficient, (funext₂ same).symm⟩

theorem countable_protocols (O : Oracle) :
    {P : ∀ t, Protocol (Str (a t)) (Str (b t)) (Str (m t)) F2 | ∃ B, IsEfficientProtocol (.oracles O B) P}.Countable := by
  refine Set.MapsTo.countable_of_injOn
    (f := fun P => (fun t => (P t).messages, (fun t => uncurry (P t).sayA, fun t => uncurry (P t).sayB),
      fun t => uncurry (P t).keyA, fun t => uncurry (P t).keyB)) ?_ ?_
    (countable_polyTime.prod (((countable_efficientWith O).prod (countable_efficientWith O)).prod
      ((countable_efficientWith O).prod (countable_efficientWith O))))
  · exact fun P ⟨_, h⟩ => ⟨h.sizes.ptime.snd.snd.snd.polyTime, ⟨h.sayA, h.sayB⟩, h.keyA, h.keyB⟩
  · refine Set.LeftInvOn.injOn (f₁' := fun (n, say, key) t =>
      ⟨unif _, unif _, n t, curry (say.1 t), curry (say.2 t), curry (key.1 t), curry (key.2 t)⟩) ?_
    rintro P ⟨_, h⟩
    funext t
    simp only [← (h.coins t).1, ← (h.coins t).2, curry_uncurry]

theorem countable_transfers (O : Oracle) :
    {T : ∀ t, Transfer (a t) (b t) (m t) | ∃ B, IsTransfer (.oracles O B) T}.Countable :=
  Set.MapsTo.countable_of_injOn (f := fun T μ σ t => (T t).run μ σ)
    (fun _ ⟨B, h⟩ => by exact fun μ σ => ⟨B, h.efficient μ σ⟩)
    (Set.LeftInvOn.injOn (f₁' := fun P t =>
      ⟨(P 0 0 t).messages, fun μ => (P μ 0 t).sayA, fun σ => (P 0 σ t).sayB, fun σ => (P 0 σ t).keyB⟩) fun _ _ => rfl)
    (Set.countable_pi fun _ => Set.countable_pi fun _ => countable_protocols O)

theorem countable_encryptions (O : Oracle) :
    {E : ∀ t, Encryption (Str (a t)) (Str (b t)) F2 (Str (m t)) | ∃ B, IsEncryption (.oracles O B) E}.Countable :=
  Set.MapsTo.countable_of_injOn
    (f := fun E => (fun t (_ : Unit) => (E t).gen, fun t => uncurry (E t).enc, fun t => uncurry (E t).dec))
    (fun _ ⟨_, h⟩ => by exact ⟨h.gen, h.enc, h.dec⟩)
    (Set.LeftInvOn.injOn (f₁' := fun x t => ⟨x.1 t (), curry (x.2.1 t), curry (x.2.2 t)⟩) fun _ _ => rfl)
    ((countable_pptWith O).prod ((countable_pptWith O).prod (countable_efficientWith O)))

end WhiteBox
