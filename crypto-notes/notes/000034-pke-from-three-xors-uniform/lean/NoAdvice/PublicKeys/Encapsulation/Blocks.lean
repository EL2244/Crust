import NoAdvice.PublicKeys.Encapsulation.Simulation

/-! # Key encapsulation: making the capsule uniform

The blocks of the capsule, and then the last tag, become uniform one after another. Each step punctures one key at its
name, which makes the value there uniform. That value is used only once, unless the previous key leads to the same name,
which is rare. The proof for circuits fixes the name and the other keys. Our reduction draws them. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst
namespace NoAdvice.Encapsulation
open Fast Pke Pke.Path Pke.Path.Parts Unif
reuse Pke.Path in ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain : Parts.Computed.view Parts.Computed.hybrid
reuse Pke.Path.Parts in ThreeXors.PublicKeys.KeyEncapsulation.MakingBlocksUniform :
  Opening puncture puncture_self puncture_update opening view_opening hybrid_opening Leads Leads.congr mask
  view_puncture_congr hybrid_puncture_congr pr_leads

/-! ## Punctured views at one parameter -/

/-- A view, as a function of the coins of a hybrid, of further coins Z, and of keys that may be punctured. -/
abbrev Recipe (n ρ s : ℕ) (Ks R₀ E₀ R₁ E₁ Z : Type) : Type :=
  Advice n ρ s Ks R₀ R₁ → Z → (Fin (ρ + 2) → CutKey n ρ s Ks) → View n ρ s Ks E₀ E₁

section One
variable {n ρ s : ℕ} {Ks R₀ E₀ R₁ E₁ Z : Type} [AddCommGroup Ks] (S : Parts n ρ s Ks R₀ E₀ R₁ E₁)

/-- The name at which the sender evaluates key number J. -/
def nameAt (ξ : Advice n ρ s Ks R₀ R₁) (J : Fin (ρ + 2)) : Blocks (ρ + 1) s := name (start s ξ.1) ξ.2.2 J

/-- The view needs of key number J only its *opening*: the value at its name, and the keys beside the path there. -/
def UsesOpening (J : Fin (ρ + 2)) (Φ : Recipe n ρ s Ks R₀ E₀ R₁ E₁ Z) : Prop :=
  ∀ ξ z K, Φ ξ z (puncture K J (nameAt ξ J) (opening S (nameAt ξ J) (K J))) = Φ ξ z fun j => whole (K j)

variable [Finite Ks] [Finite R₀] [Nonempty R₀] [Finite R₁] [Nonempty R₁] [Finite Z] [Nonempty Z]

/-- The view with whole keys. -/
def intact (Φ : Recipe n ρ s Ks R₀ E₀ R₁ E₁ Z) : Law (View n ρ s Ks E₀ E₁) :=
  law fun q : (Advice n ρ s Ks R₀ R₁ × KeyChain n ρ) × Z => Φ q.1.1 q.2 fun j => whole (q.1.2 j)

/-- The view in which the opening of key number J, at the name ν, has the law `μ ν`. -/
def opened (J : Fin (ρ + 2)) (Φ : Recipe n ρ s Ks R₀ E₀ R₁ E₁ Z) (μ : Blocks (ρ + 1) s → Law (Opening n ρ s Ks)) :
    Law (View n ρ s Ks E₀ E₁) :=
  (unif (Advice n ρ s Ks R₀ R₁ × KeyChain n ρ)).bind fun ξ => (μ (nameAt ξ.1 J)).bind fun w =>
    law fun z => Φ ξ.1 z (puncture ξ.2 J (nameAt ξ.1 J) w)

/-- All the programs are simulated, and the capsule and the last tag are uniform. -/
def simulatedView : Law (View n ρ s Ks E₀ E₁) := intact fun ξ (t : Tag ρ s Ks) k => S.view ξ.1 ξ.2.1 k ξ.2.2 t

variable {S} {J : Fin (ρ + 2)} {Φ Φ' : Recipe n ρ s Ks R₀ E₀ R₁ E₁ Z}

/-- The opening may be taken from a fresh key. -/
theorem UsesOpening.intact_eq (uses : UsesOpening S J Φ) : intact Φ = opened J Φ fun ν => law (opening S ν) := by
  rw [intact, (isPart_update J).snd.law_prod_eq]
  refine Law.bind_congr _ fun ξ => (law_prod _).trans (Law.bind_congr (unif _) fun k => law_congr fun z => ?_)
  simp only [← uses ξ.1 z, puncture_update, Function.update_self]

/-- The previous key rarely leads to the name, so that case may be ignored. -/
theorem close_opened (same : ∀ ξ K, ¬Leads S ξ.1 ξ.2.2 K J →
      (law fun p : Opening n ρ s Ks × Z => Φ ξ p.2 (puncture K J (nameAt ξ J) p.1)) =
        law fun p : Opening n ρ s Ks × Z => Φ' ξ p.2 (puncture K J (nameAt ξ J) p.1)) :
    Close (2 / 2 ^ s) (opened J Φ fun _ => unif _) (opened J Φ' fun _ => unif _) :=
  (Close.of_bad _ fun ξ good => ((law_prod _).symm.trans (same ξ.1 ξ.2 good)).trans (law_prod _)).mono
    (pr_leads (S := S) J)

variable (S)

/-- Once the opening of key j is uniform, block j may be a fresh coin. -/
theorem close_block (j : Fin (ρ + 1)) : Close (2 / 2 ^ s)
    (opened j.castSucc (fun ξ (_ : V s) => S.hybrid j ξ.1 ξ.2.1 ξ.2.2) fun _ => unif _)
    (opened j.castSucc (fun ξ w => S.hybrid (j + 1) ξ.1 ξ.2.1 (Function.update ξ.2.2 j w)) fun _ => unif _) := by
  refine close_opened (S := S) fun ⟨x, ω, y⟩ K good => ?_
  dsimp only [nameAt]
  generalize eq : name (start s x) y j.castSucc = ν
  -- The coin and the block of the value trade places, and the tag of the value absorbs the change of the mask.
  let g := mask S (K j.succ) ν
  rw [← law_comp (law_bijective (Function.Involutive.bijective (f := fun p : Opening n ρ s Ks × V s =>
    ((p.1.1, p.1.2.1 + g p.1.2.2 - g p.2, p.2), p.1.2.2)) fun p => by simp))]
  refine law_congr fun ⟨⟨L, o⟩, w⟩ => Eq.trans ?_ (hybrid_puncture_congr (o := (o.1 + g o.2 - g w, w))
    ((name_update _ _ w le_rfl).trans eq)
    (fun leads => good (Leads.congr leads fun l lt => Function.update_of_ne (Fin.ne_of_lt lt) ..))
    (sub_add_cancel _ _))
  simp only [Parts.hybrid, complete_eq_succ j, puncture_self, eq, cutPrf_cut_self]

/-- Once the opening of the last key is uniform, the last tag may be a fresh coin. -/
theorem close_tag : Close (2 / 2 ^ s)
    (opened (Fin.last _) (fun ξ (_ : Tag ρ s Ks) => S.hybrid (ρ + 1) ξ.1 ξ.2.1 ξ.2.2) fun _ => unif _)
    (opened (Fin.last _) (fun ξ t k => S.view ξ.1 ξ.2.1 k ξ.2.2 t) fun _ => unif _) := by
  refine close_opened (S := S) fun ⟨x, ω, y⟩ K good => ?_
  have eq := name_last (start s x) y
  simp only [nameAt, eq]
  -- The coin and the tag of the value trade places.
  rw [← law_comp (law_bijective (Function.Involutive.bijective (f := fun p : Opening n ρ s Ks × Tag ρ s Ks =>
    ((p.1.1, p.2, p.1.2.2), p.1.2.1)) fun _ => rfl))]
  refine law_congr fun ⟨⟨L, o⟩, t⟩ =>
    Eq.trans ?_ (view_puncture_congr (o := (t, o.2)) eq good (fun i hi => absurd hi i.castSucc_ne_last) t)
  have all (φ) : complete (Ks := Ks) φ (ρ + 1) (start s x) y = y := funext fun i => complete_of_lt i.2
  simp only [Parts.hybrid, all, puncture_self, cutPrf_cut_self]

end One

/-! ## The reduction -/

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {n ρ s : α → ℕ} {Ks R₀ E₀ R₁ E₁ : α → Type}
  [∀ a, Bits (Ks a)] [∀ a, Coded (Ks a)] [∀ a, Coded (Idx (Ks a))]
  [∀ a, AddCommGroup (Ks a)] [∀ a, LinearBits (Ks a)] [∀ a, Finite (Ks a)]
  [∀ a, Coded (R₀ a)] [∀ a, Finite (R₀ a)] [∀ a, Nonempty (R₀ a)] [∀ a, Coded (E₀ a)]
  [∀ a, Coded (R₁ a)] [∀ a, Finite (R₁ a)] [∀ a, Nonempty (R₁ a)] [∀ a, Coded (E₁ a)]
  {S : ∀ a, Parts (n a) (ρ a) (s a) (Ks a) (R₀ a) (E₀ a) (R₁ a) (E₁ a)}

namespace SecureParts
variable (h : SecureParts e S)
include h

section Puncturing
variable {ι Z : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (Z a)] [∀ a, Finite (Z a)] [∀ a, Nonempty (Z a)]
  (J : ∀ a, ι a → Fin (ρ a + 2)) (Φ Φ' : ∀ a, ι a → Recipe (n a) (ρ a) (s a) (Ks a) (R₀ a) (E₀ a) (R₁ a) (E₁ a) (Z a))

variable (e S) in
/-- The views `Φ a i` are computed, and need only the opening of key number `J a i`. -/
structure Opens : Prop where
  uses : ∀ a i, UsesOpening (S a) (J a i) (Φ a i)
  time : PTime (ext e fun a => ι a × Advice (n a) (ρ a) (s a) (Ks a) (R₀ a) (R₁ a) × Z a ×
    (Fin (ρ a + 2) → CutKey (n a) (ρ a) (s a) (Ks a))) fun p => Φ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

variable {J Φ Φ'} (hZ : Coins e Z) (hJ : PTime (ext e ι) fun p => J p.1 p.2)
include hZ hJ

/-- In such a view, the opening may be made uniform. -/
theorem uniform_opening (opens : Opens e S J Φ) :
    Secure (ext e ι) (fun p => intact (Φ p.1 p.2)) fun p => opened (J p.1 p.2) (Φ p.1 p.2) fun _ => unif _ := by
  lengths_of h
  have random : LooksUniform (ext e fun a => Blocks (ρ a + 1) (s a)) fun p => opening (S p.1) p.2 :=
    Generator.leaving (e := ext e fun a => Blocks (ρ a + 1) (s a)) (P := fun p => (S p.1).tree) (z := fun p => flat p.2)
      h.double.weaken h.leaf.weaken (h.computed.toComputed.pull _ ptree_ext).tree
      (by ptime) (by ptime) (by ptime) (by ptime)
  have : PTime (ext e fun a => KeyChain (n a) (ρ a) × Fin (ρ a + 2) × Blocks (ρ a + 1) (s a) ×
      Opening (n a) (ρ a) (s a) (Ks a)) fun p => puncture p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    unfold puncture
    ptime
  have : PTime (ext e fun a => Advice (n a) (ρ a) (s a) (Ks a) (R₀ a) (R₁ a) × Fin (ρ a + 2))
      fun p => nameAt p.2.1 p.2.2 := by
    unfold nameAt
    ptime
  have := opens.time
  exact Secure.reduction_random random
    (fun p => Advice (n p.1) (ρ p.1) (s p.1) (Ks p.1) (R₀ p.1) (R₁ p.1) × KeyChain (n p.1) (ρ p.1))
    (fun p ξ => ⟨p.1, nameAt ξ.1 (J p.1 p.2)⟩)
    (fun p ξ w (z : Z p.1) => Φ p.1 p.2 ξ.1 z (puncture ξ.2 (J p.1 p.2) (nameAt ξ.1 (J p.1 p.2)) w))
    (fun p => (opens.uses p.1 p.2).intact_eq) fun _ => rfl

/-- So two such views look alike if they are close once the opening is uniform. -/
theorem of_puncture (left : Opens e S J Φ) (right : Opens e S J Φ') (close : ∀ a i,
      Close (2 / 2 ^ s a) (opened (J a i) (Φ a i) fun _ => unif _) (opened (J a i) (Φ' a i) fun _ => unif _)) :
    Secure (ext e ι) (fun p => intact (Φ p.1 p.2)) fun p => intact (Φ' p.1 p.2) := by
  have rare : Negligible e fun a => 2 / 2 ^ s a := h.seed.mono fun a => by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']
    exact pow_le_pow_right₀ one_le_two (h.lengths a).2
  exact ((h.uniform_opening hZ hJ left).trans (.of_close (fun p => close p.1 p.2) rare.weaken)).trans
    (h.uniform_opening hZ hJ right).symm

end Puncturing

/-- One more block of the capsule becomes uniform. -/
theorem next_block : Secure (ext e fun a => Fin (ρ a + 1)) (fun p => hybridView (S p.1) p.2)
    fun p => hybridView (S p.1) (p.2 + 1) := by
  lengths_of h
  have := Parts.Computed.hybrid h.computed
  have step := h.of_puncture (Z := fun a => V (s a)) (J := fun a (j : Fin (ρ a + 1)) => j.castSucc)
    (Φ := fun a j ξ _ => (S a).hybrid j ξ.1 ξ.2.1 ξ.2.2)
    (Φ' := fun a j ξ w => (S a).hybrid (j + 1) ξ.1 ξ.2.1 (Function.update ξ.2.2 j w)) (by ptime) (by ptime)
    ⟨fun _ _ _ _ _ => hybrid_opening le_rfl rfl, by ptime⟩
    ⟨fun _ _ _ w _ => hybrid_opening (Nat.le_succ _) (name_update _ _ w le_rfl), by ptime⟩ fun a => close_block (S a)
  exact step.congr (fun _ => (law_fst _).symm) fun p => (law_comp (isPart_update p.2).snd.snd.fst.law_set _).symm

/-- The last tag becomes uniform. -/
theorem last_tag : Secure e (fun a => hybridView (S a) (ρ a + 1)) fun a => simulatedView (S a) := by
  lengths_of h
  have := Parts.Computed.view h.computed
  have := Parts.Computed.hybrid h.computed
  have step := h.of_puncture (ι := fun _ => Unit) (Z := fun a => Tag (ρ a) (s a) (Ks a)) (J := fun _ _ => Fin.last _)
    (Φ := fun a _ ξ _ => (S a).hybrid (ρ a + 1) ξ.1 ξ.2.1 ξ.2.2) (Φ' := fun a _ ξ t k => (S a).view ξ.1 ξ.2.1 k ξ.2.2 t)
    (by ptime) (by ptime) ⟨fun _ _ _ _ _ => hybrid_opening le_rfl rfl, by ptime⟩
    ⟨fun _ _ _ t _ => view_opening rfl t, by ptime⟩ fun a _ => close_tag (S a)
  exact (step.pull (e' := e) fun a => ⟨a, ()⟩).congr (fun _ => (law_fst _).symm) fun _ => rfl

/-- **The capsule and the last tag look uniform,** beside the simulated programs. -/
theorem hybrid_simulated : Secure e (fun a => hybridView (S a) 0) fun a => simulatedView (S a) :=
  (Secure.chain (fun a => hybridView (S a)) h.computed.rounds.succ h.next_block).trans h.last_tag

end SecureParts
end NoAdvice.Encapsulation
