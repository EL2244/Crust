import ThreeXors.Compression.NoiseSpaces.CountingWindowIndices
import ThreeXors.Compression.NoiseSpaces.ProductsAreThin
import ThreeXors.ThinTables.Tables.SumsOfBlindSpaces

/-! # Few windows, and large ones

A form of Lemma 24.57(e),(f). Every window of a noise design is thick, and there are only 2^O(u) of them. So each space
of the noise is a sum of few spaces `Bl W` with large `W` (`spanned_chart`). If there are enough chunk strings, then
every base datum has a noise design (`Base.exists_sys`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Finset

/-- A sum of spaces `Bl (W i)` over few indices `i` is spanned by these windows. -/
theorem Spanned.biSup {X ι : Type} {U a c : ℕ} {P : Finset X → Prop} {p : ι → Prop} {W : ι → Finset X}
    (h : CardLe U {i // p i} a) (hc : U ^ a ≤ 2 ^ c) (hW : ∀ i, p i → P (W i)) :
    Spanned (⨆ (i) (_ : p i), Bl (W i)) c P :=
  have := h.finite
  have := Fintype.ofFinite {i // p i}
  ⟨{i // p i}, this, fun i => W i, Nat.card_eq_fintype_card.ge.trans (h.le.trans hc), fun i => hW i i.2,
    iSup_subtype'⟩

end Pke.Keys

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X]

/-- **Lemma 24.57(e).** Every window of every space is thick, since it contains a feasible zone term. -/
theorem Sized.IsIdx.thick {w : World Nd C X} {N : Sys w} {s o} (h : N.IsIdx s o) :
    w.ground.Thick (N.indexWindow o) := by
  have upper {θ} (h : w.ground.Feasible θ) : w.ground.Thick (w.meet θ) := h.thick_meet
  have final {c φ} (h : w.ground.Terminal c φ) : w.ground.Thick (w.real φ) := by
    simpa using upper (Ground.Terminal.feasible h)
  have cont {c} (h : N.IsFactorContent c) : w.ground.Thick (N.contentWindow c) :=
    h.feasible_old.thick.mono (N.oldOf_subset_contentWindow c)
  have helper {v a} (h : N.IsHelperIndex v) : w.ground.Thick (N.helperWindow v a) :=
    (cont h.cont).mono (N.contentWindow_subset_helperWindow v a)
  cases s <;> cases o <;> try exact h.elim
  case S.atom => exact final h
  case P.set => exact upper (N.feasible_of_mem_PP h)
  case L.leg => exact (upper (Ground.feasible_of_real (Sys.real_inside h.1))).mono Sys.meet_inside_subset
  case C.cont => exact cont h.1
  case B.base => exact Ground.Feasible.thick (t := (true, _)) (Ground.IsBase.feasible h)
  case M.atom => exact final h
  all_goals exact helper h.2.1

variable {w : World Nd C X} [Finite Nd]

instance : Finite {θ // w.ground.Feasible θ} := let ⟨_, h⟩ := w.exists_small 0; h.feasible.finite
instance (c) : Finite {lam // ∃ k, w.ground.IsLaneCore c k lam} :=
  let ⟨_, h⟩ := w.exists_small 0; (h.factorCores c).finite
instance (c) : Finite {t // ∃ k g, w.ground.IsHTag c k g t} := let ⟨_, h⟩ := w.exists_small 0; (h.helperTags c).finite
instance (p : Datum w.ground) : Finite {q : Slot × Triple w.At // p.IsState q.1 q.2} :=
  let ⟨_, h⟩ := w.exists_small 0; (h.states p).finite
instance (p : Datum w.ground) : Finite {x // ∃ π, p.IsCarrier π x} :=
  let ⟨_, h⟩ := w.exists_small 0; (h.carriers p).finite

namespace Sized

variable (G : Sized w)

omit [Finite Nd] in
/-- The hypotheses of the counting lemmas hold for some `u` and `a`. So the index sets below are finite. -/
theorem exists_small : ∃ u a, w.Small G.L₀ 1 u ∧ G.nLeg ≤ (2 ^ u) ^ a ∧ ∀ e, G.nH e ≤ (2 ^ u) ^ a := by
  obtain ⟨u, h⟩ := w.exists_small G.L₀
  have key {n a : ℕ} (e : n ≤ a) : n ≤ (2 ^ u) ^ a := e.trans (Nat.lt_pow_self h.two_le).le
  exact ⟨u, G.nLeg + G.nH false + G.nH true, h, key (by omega), fun e => key (by cases e <;> omega)⟩

instance : Finite {y // G.IsName y} := let ⟨_, _, h, ha, _⟩ := G.exists_small; (h.names ha).finite
instance : Finite {d // G.IsLeg d} := let ⟨_, _, h, ha, _⟩ := G.exists_small; (h.legs ha).finite
instance : Finite {c // G.IsFactorContent c} := let ⟨_, _, h, ha, _⟩ := G.exists_small; (h.factorContents ha).finite
instance : Finite {v // G.IsHName v} := let ⟨_, _, h, ha, hb⟩ := G.exists_small; (h.helperNames ha hb).finite
instance : Finite {v // G.IsHelperIndex v} := let ⟨_, _, h, ha, hb⟩ := G.exists_small; (h.helperIndices ha hb).finite
instance : Finite {o // ∃ s, G.IsIdx s o} := let ⟨_, _, h, ha, hb⟩ := G.exists_small; (h.indices ha hb).finite
instance (s) : Finite {o // G.IsIdx s o} :=
  .of_injective (β := {o // ∃ s, G.IsIdx s o}) (fun o => ⟨o.1, s, o.2⟩) fun _ _ e => Subtype.ext (by simpa using e)

end Sized

namespace Sys

variable {N N' : Sys w} {k u a b c d : ℕ}

/-- Lemma 24.57(e): if the set system is κ-wise `d`-intersecting, then each space has at most 2^c windows, each with at
least `d` coordinates. -/
theorem spanned (h : w.Small N.L₀ k u) (ha : N.nLeg ≤ (2 ^ u) ^ a) (hb : ∀ e, N.nH e ≤ (2 ^ u) ^ b)
    (hc : (2 ^ u) ^ (17 * w.Q k + a + b) ≤ 2 ^ c) (hσ : w.σ.Meets w.ground.κ d) (s : Spc w.p) :
    Spanned (N.space s) c (d ≤ ·.card) :=
  .biSup ((h.indices ha hb).of_imp fun _ ho => ⟨s, ho⟩) hc fun _ ho => ho.thick.le_card hσ

/-- The same for the spaces of all the coins of the noise, for two designs of different sheets. -/
theorem spanned_chart (hme : N'.me = !N.me) (h : w.Small N.L₀ k u) (ha : N.nLeg ≤ (2 ^ u) ^ a)
    (hb : ∀ e, N.nH e ≤ (2 ^ u) ^ b) (h' : w.Small N'.L₀ k u) (ha' : N'.nLeg ≤ (2 ^ u) ^ a)
    (hb' : ∀ e, N'.nH e ≤ (2 ^ u) ^ b) (hc : (2 ^ u) ^ (17 * w.Q k + a + b) ≤ 2 ^ c) (hσ : w.σ.Meets w.ground.κ d)
    (j) : Spanned (N.chart.space N'.chart j) c (d ≤ ·.card) := by
  rcases j with g | l | q | l
  exacts [(congrArg (Spanned · c _) (chart_M hme g)).mpr (spanned h ha hb hc hσ _), spanned h ha hb hc hσ _,
    spanned h ha hb hc hσ _, spanned h' ha' hb' hc hσ _]

omit [Finite Nd] in
/-- The noise specification has at most p₁ products. -/
theorem card_chart_plane_le (N : Sys w) : Fintype.card N.chart.Plane ≤ planeBound w.p N.L₀ w.L.nI := by
  rw [← Nat.card_eq_fintype_card]
  exact card_planes_le ..

end Sys

/-- **Lemma 24.57(f).** If there are enough chunk strings, then every base datum has a noise design, with any given
number of levels and sizes of the index sets. The three encodings are chosen in turn. -/
theorem Base.exists_sys (p : Base w.ground) {L₀ nLeg k u a b : ℕ} {nH : Bool → ℕ} (h : w.Small L₀ k u)
    (ha : nLeg ≤ (2 ^ u) ^ a) (hb : ∀ e, nH e ≤ (2 ^ u) ^ b)
    (hC : (2 ^ u) ^ (17 * w.Q k + a + b) ≤ Nat.card (C.Area → C.Chunk)) :
    ∃ N : Sys w, N.toBase = p ∧ N.L₀ = L₀ ∧ N.nLeg = nLeg ∧ N.nH = nH := by
  have : 60 ≤ w.Q k := le_expQ ..
  -- The feasible zone terms depend on none of the encodings.
  obtain ⟨enc₁, h₁⟩ := h.terms.mono.exists_injOn hC
  -- Once enc₁ is fixed, so are the names and the helper names, and we can count and encode them.
  let G : Sized w := ⟨⟨p, enc₁, h₁⟩, L₀, nLeg, nH⟩
  obtain ⟨enc₂, h₂⟩ := ((h.names (G := G) ha).of_range (p := fun q => ∃ π, G.IsName ⟨π, q.1, q.2⟩)
    (fun y => (y.1.x, y.1.j)) fun _ ⟨_, hy⟩ => ⟨⟨_, hy⟩, rfl⟩).mono.exists_injOn hC
  obtain ⟨enc₃, h₃⟩ := (h.helperNames (G := G) ha hb).mono.exists_injOn hC
  refine ⟨⟨G, fun y => enc₂ (y.x, y.j), ?_, fun _ _ e e' => by rw [e, e'], enc₃, h₃⟩, rfl, rfl, rfl, rfl⟩
  rintro ⟨π, x, j⟩ ⟨π', x', j'⟩ e e' rfl eq
  cases h₂ ⟨_, e⟩ ⟨_, e'⟩ eq
  rfl

end Pke.IndependentFactors.Noise
