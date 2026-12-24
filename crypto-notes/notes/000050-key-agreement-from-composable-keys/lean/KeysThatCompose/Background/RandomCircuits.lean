import KeysThatCompose.Background.Groups
import KeysThatCompose.Background.Levels

/-!
# Reductions that sample

A reduction often has to draw from a distribution, such as a uniform key, that fair coins can only approximate. The
paper treats these draws as exact. Here they are made by a circuit with coins, to within `2⁻ⁿ`, and an error of that
size does no harm.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Filter

/-! ## Circuits with coins -/

section
variable {X Y Z : Type} [Bits X] [Bits Y] [Bits Z] {f : X → Law Y} {T : Y → Law Z} {s t : ℕ} {δ ε : ℝ}

theorem hasRandomCirc_pure {g : X → Y} (h : HasCirc g s) : HasRandomCirc (fun x => Law.pure (g x)) s :=
  ⟨0, Nat.zero_le s, fun p => g p.1, h.comp_proj IsProj.id.fst, fun x => (law_const (g x)).symm⟩

theorem hasRandomCirc_bind (hf : HasRandomCirc f s) (hT : HasRandomCirc T t) :
    HasRandomCirc (fun x => (f x).bind T) (t + s) := by
  obtain ⟨r, few, g, circ, eq⟩ := hf
  obtain ⟨r', few', g', circ', eq'⟩ := hT
  have first : HasCirc (fun p : X × Str (r + r') => g (p.1, fun i => p.2 (Fin.castAdd r' i))) s :=
    circ.comp_proj (by fun_prop)
  have rest : IsProj fun (p : X × Str (r + r')) i => p.2 (Fin.natAdd r i) := by fun_prop
  refine ⟨r + r', by omega, _, (circ'.comp (first.prodMk (rest.hasCirc (s := 0)))).mono (by omega), fun x => ?_⟩
  calc (f x).bind T = law fun ρ : Str r × Str r' => g' (g (x, ρ.1), ρ.2) := by simp only [law_prod, eq, law_bind, eq']
    _ = _ := (law_equiv (Fin.appendEquiv r r').symm _).symm

/-- A circuit of size `s` with fair coins samples `f x` to within `δ`, for every `x`. -/
def HasNearCirc (f : X → Law Y) (s : ℕ) (δ : ℝ) : Prop := ∃ g, HasRandomCirc g s ∧ ∀ x, Close δ (g x) (f x)

theorem HasNearCirc.bind (hf : HasNearCirc f s δ) (hT : HasRandomCirc T t) :
    HasNearCirc (fun x => (f x).bind T) (t + s) δ :=
  let ⟨_, circ, close⟩ := hf
  ⟨_, hasRandomCirc_bind circ hT, fun x => (close x).bind_left T⟩

/-- Samples that look alike still look alike after a small circuit has processed them. -/
theorem HasNearCirc.indist {μ ν : Law X} (hf : HasNearCirc f s δ) (h : μ ≈[t + s, ε] ν) :
    μ.bind f ≈[t, δ + ε + δ] ν.bind f :=
  let ⟨_, circ, close⟩ := hf
  ((Close.bind μ close).symm.indist.trans (h.bind_random circ le_rfl)).trans (Close.bind ν close).indist

end

/-! ## Circuits from algorithms -/

section
variable {α : Type} {e : α → Tree} {I X Y : α → Type} [∀ a, Coded (I a)] [∀ a, Bits (X a)] [∀ a, Coded (X a)]
  [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))]

/-- Whatever is written in polynomially many bits has a short code. -/
theorem bounded_of_pspace (h : PSpace e X) : Bounded e X := by
  have positions := h.idx
  have tables : Bounded e fun a => Idx (X a) → F2 := by ptime
  exact .of_psize <| (PTime.size h.write).pull_of_size id <|
    (PBound.size.add ((tables.pull Sigma.fst .self).psize fun p : Σ a, X a => bits p.2)).add (.const 1)

/-- An algorithm that samples to any precision has circuits of polynomial size. -/
theorem exists_nearCirc {f : ∀ a, X a → Law (Y a)} {k : α → ℕ} (h : PApprox (ext e X) fun p => f p.1 p.2)
    (hk : PTime e k) (hX : PSpace e X) (hY : PSpace e Y) :
    ∃ s, PBound e s ∧ ∀ a, HasNearCirc (f a) (s a) (1 / 2 ^ k a) := by
  obtain ⟨ρ, sample, close⟩ := h.exists_sample (k := fun p => k p.1) hk.weaken
  obtain ⟨r, g, hr, hg, eq⟩ := PSample.common (Z := fun a _ => Y a) (f := fun a x => ρ ⟨a, x⟩) sample
    (bounded_of_pspace hX)
  obtain ⟨s, hs, circ⟩ := PTime.hasCirc (e := e) (f := fun a (p : X a × Str (r a)) => g a p.1 p.2) (by ptime)
    (by ptime) hY
  exact ⟨_, hr.pbound.add hs, fun a => ⟨fun x => ρ ⟨a, x⟩,
    ⟨r a, Nat.le_add_right .., _, (circ a).mono (Nat.le_add_left ..), eq a⟩, fun x => close ⟨a, x⟩⟩⟩

/-- The same, with one bound for all values of a short parameter `i` that is wired in. -/
theorem exists_nearCirc_forall {f : ∀ a, I a → X a → Law (Y a)} {k : α → ℕ}
    (h : PApprox (ext (ext e I) fun p => X p.1) fun p => f p.1.1 p.1.2 p.2) (hk : PTime e k) (hI : Bounded e I)
    (hX : PSpace e X) (hY : PSpace e Y) : ∃ s, PBound e s ∧ ∀ a i, HasNearCirc (f a i) (s a) (1 / 2 ^ k a) := by
  obtain ⟨s, hs, near⟩ := exists_nearCirc (f := fun p : Σ a, I a => f p.1 p.2) h hk.weaken (hX.pull _ ptree_ext)
    (hY.pull _ ptree_ext)
  obtain ⟨b, hb, le⟩ := hs.exists_forall_le hI
  exact ⟨b, hb, fun a i => (near ⟨a, i⟩).imp fun _ h => ⟨h.1.mono (le ⟨a, i⟩), h.2⟩⟩

/-- A uniform member of a short list can be drawn to any precision. -/
theorem puniform_of_listed [∀ a, Fintype (I a)] [∀ a, Nonempty (I a)] (h : Listed e I) : PUniform e I := by
  obtain ⟨number, -, member⟩ := h.exists_equivFin
  have size (a) : Fintype.card (I a) - 1 + 1 = Fintype.card (I a) := Nat.sub_add_cancel Fintype.card_pos
  have member := member.unlam
  have draw : PApprox e fun a => law fun i : Fin (Fintype.card (I a) - 1 + 1) =>
      (number a).symm ⟨i.val, i.2.trans_eq (size a)⟩ :=
    .law (.fin (by ptime)) (member.substAlong (f := fun a j => (number a).symm j) _ ptree_ext (by ptime))
  exact ⟨inferInstance, inferInstance, draw.congr fun a =>
    (law_bijective ((finCongr (size a)).trans (number a).symm).bijective).symm⟩

end

/-! ## Levels of security -/

variable {L : Level} [Robust L]

/-- A reduction may add polynomially many gates and multiply the advantage by a polynomial. It may assume that errors
of size `2⁻ⁿ` are below the advantage, and that the resulting advantage is at most 1. -/
theorem reduce_with_loss {P Q : ℕ → ℕ → ℝ → Prop} {gates : ℕ → ℕ} (h : L P) (hP : Monotonic P) (hQ : Monotonic Q)
    (few : PBound enc gates) (loss : ℕ → ℕ) (small : PBound enc loss)
    (step : ∀ᶠ n in atTop, ∀ S (ε : ℝ), 1 / 2 ^ n ≤ ε → loss n * ε ≤ 1 → P n (S + gates n) ε → Q n S (loss n * ε)) :
    L Q := by
  have both := Robust.and h (Robust.of_le_inv_two_pow (.of_forall fun _ => le_rfl)) hP (monotonic_le _)
  have unless_trivial : L fun n S ε => ε ≤ 1 → Q n S ε := Robust.of_reduces both <|
    .linear (hP.and (monotonic_le _)) (fun _ _ _ _ _ h hS hε le => hQ (h (hε.trans le)) hS hε) (.const 1)
      (polyBounded_of_pbound few) (polyBounded_of_pbound small) <|
    step.mono fun n step S ε _ h le => step S ε h.2 le (by simpa only [one_mul] using h.1)
  refine Robust.of_reduces unless_trivial ⟨1, .of_forall fun n S T pos le h => ?_⟩
  have le : S ≤ T := (le_max_left S n).trans (by simpa only [pow_one] using le)
  exact hQ.of_le (h (by simpa using one_div_natCast_le Nat.one_pos (pos.trans_le le))) pos le

variable {X : ℕ → Type} [∀ n, Bits (X n)] {μ ν π : ∀ n, Law (X n)}

theorem indistinguishable_symm (h : Indistinguishable μ ν L) : Indistinguishable ν μ L :=
  Robust.imp (L := L) h (monotonic_indist μ ν) (.of_forall fun _ _ _ h => h.symm)

theorem indistinguishable_trans (h : Indistinguishable μ ν L) (h' : Indistinguishable ν π L) :
    Indistinguishable μ π L :=
  reduce_with_loss (L := L) (Robust.and h h' (monotonic_indist μ ν) (monotonic_indist ν π)) (by monotonic)
    (monotonic_indist μ π) (.const 0) (fun _ => 2) (.const 2)
    (.of_forall fun _ _ _ _ _ h => (h.1.trans h.2).mono le_rfl (by push_cast; linarith))

end KeysThatCompose
