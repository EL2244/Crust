import BlockCiphers.SumsOfProducts.NumberOnTheForehead.AbsorbingOneUnit

/-! On a single level, `m` units that share a group of old players are combined into one unit, whose words are
longer by a factor `γ` (`red_level`). The vector hidden from each new player is then guessed, and an old player
verifies the guess. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

open scoped Pointwise

variable {K Y Ω P : Type} [Field K] [Fintype K] [CharP K 2] [DecidableEq P] (μ : Gauge K Y (Ω → K))
  {C : P → Subalgebra K (Ω → K)} {p : Params} {V : ℕ}

/-- The longer word has room for the binary digits of the vector and the masks of one player. -/
theorem card_join_le (hp : p.Valid) (hV : 1 ≤ V) :
    p.lam * Fintype.card (Fin V ⊕ Fin p.q × MaskIdx p.L V) ≤ p.γ * V := by
  have hw : width V (steps p.L) ≤ 2 * (steps p.L + 1) * V := by
    rw [width_eq]
    nlinarith
  calc p.lam * Fintype.card (Fin V ⊕ Fin p.q × MaskIdx p.L V)
      = p.lam * (V + p.q * Fintype.card (MaskIdx p.L V)) := by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    _ ≤ p.lam * (V + p.q * (p.L * steps p.L * (2 * (steps p.L + 1) * V))) := by
        gcongr
        exact (card_maskIdx _ _).trans (by gcongr)
    _ = p.lam * (1 + 2 * p.q * p.L * steps p.L * (steps p.L + 1)) * V := by ring
    _ ≤ p.γ * V := Nat.mul_le_mul_right V hp.growth

omit [CharP K 2] [DecidableEq P] in
/-- A merged family is a unit with respect to the old players. -/
theorem store_subset_unit (hp : p.Valid) (hK : Fintype.card K = 2 ^ p.lam) (hV : 1 ≤ V) {S S₀ X : Set P}
    (hS : S₀ ⊆ S \ X) (G : Finset P) (s : ℕ) : store μ C p S G X V s ⊆ unit μ C S₀ G (p.γ * V) := by
  simp only [store, Set.iUnion_subset_iff]
  intro α d hα hd
  let x (v : P) : Fin V ⊕ Fin p.q × MaskIdx p.L V → Ω → K := Sum.elim (α v) fun k => d v k.1 k.2
  have hx : ∀ v ∈ G, alg K (x v) ≤ known C (S₀ \ {v}) := fun v hv => alg_le.2 <| by
    rintro (i | k)
    · exact known_anti C (S' := S \ {v}) (fun u hu => ⟨(hS hu.1).1, hu.2⟩) (hα v hv i)
    · exact known_anti C (S' := S \ insert v X) (fun u hu => ⟨(hS hu.1).1, fun h => h.elim hu.2 (hS hu.1).2⟩)
        (hd v hv k.1 k.2)
  choose w hw hxw using fun v => exists_word hK.le (card_join_le hp hV) (x v)
  refine Set.subset_iUnion₂_of_subset w (fun v hv i => ⟨(hw v i).1, hx v hv (hw v i).2⟩) (μ.atom_mono ?_)
  have mem : ∀ v ∈ G, ∀ k, x v k ∈ ⨆ v ∈ G, alg K (w v) := fun v hv k => le_biSup (fun v => alg K (w v)) hv (hxw v k)
  rw [storeSpace, mul_assoc, prod_toSubmodule]
  refine mul_le_mul_right (mul_le_toSubmodule (prod_le_toSubmodule fun v hv => ?_) ?_) _
  · exact aff_pow_le_toSubmodule (fun i => mem v hv (.inl i)) _
  · refine aff_pow_le_toSubmodule (fun k => ?_) _
    exact mem k.1 k.1.2 (.inr k.2)

/-- The reduction for the `m` units belonging to a single group. -/
theorem red_group (hp : p.Valid) (hK : Fintype.card K = 2 ^ p.lam) (hV : 1 ≤ V) (hV' : V ≤ p.Vmax) {S₀ : Set P}
    {B : Fin p.m × Fin p.q → P} (hB : Function.Injective B) (hBS : ∀ b, B b ∉ S₀) {G : Finset P} (hG : ↑G ⊆ S₀)
    (hg : G.card ≤ p.g) {e : ℕ} (he : e < 2 ^ p.a') :
    Red ((∏ s, unit μ C (S₀ ∪ Set.range B) (G ∪ Finset.univ.image fun j => B (s, j)) V) *
        ∏ b, load μ C (S₀ ∪ Set.range B) (B b) V e)
      (unit μ C S₀ G (p.γ * V) * ∏ b, load μ C (S₀ ∪ Set.range B) (B b) V (e + p.N)) (p.m * p.c₁) (p.m * p.σ₁) := by
  set S := S₀ ∪ Set.range B
  -- the players that lie in a given set of rows
  let X (t : Finset (Fin p.m)) : Set P := B '' {b | b.1 ∈ t}
  have hX (t : Finset (Fin p.m)) (s : Fin p.m) : X (insert s t) = X t ∪ Set.range fun j => B (s, j) := by
    ext v
    constructor
    · rintro ⟨⟨s', j⟩, hs', rfl⟩
      rcases Finset.mem_insert.1 hs' with rfl | hs'
      exacts [.inr ⟨j, rfl⟩, .inl ⟨_, hs', rfl⟩]
    · rintro (⟨b, hb, rfl⟩ | ⟨j, rfl⟩)
      exacts [⟨b, Finset.mem_insert_of_mem hb, rfl⟩, ⟨(s, j), Finset.mem_insert_self s t, rfl⟩]
  have seat (t : Finset (Fin p.m)) (s : Fin p.m) (hs : s ∉ t) : Seating p S G (X t) fun j => B (s, j) :=
    { subset := hG.trans Set.subset_union_left
      card_le := hg
      inj := fun _ _ h => (Prod.ext_iff.1 (hB h)).2
      mem j := .inr ⟨_, rfl⟩
      notMem_group j h := hBS _ (hG h)
      notMem_used j := fun ⟨_, hb, h⟩ => hs (by rwa [hB h] at hb) }
  have fold := Red.fold (s := Finset.univ)
    (A := fun s => unit μ C S (G ∪ Finset.univ.image fun j => B (s, j)) V * ∏ j, load μ C S (B (s, j)) V e)
    (B := fun s => ∏ j, load μ C S (B (s, j)) V (e + p.N)) (T := fun t => store μ C p S G (X t) V t.card)
    (c := p.c₁) (σ := p.σ₁) fun t _ s _ hs => by
      have ht : t.card < p.m := by simpa using t.card_lt_univ_of_notMem hs
      rw [mul_right_comm, mul_comm _ (store μ C p S G (X (insert s t)) V _), hX, Finset.card_insert_of_notMem hs]
      exact red_absorb μ hp hK hV hV' (seat t s hs) ht he
  rw [Finset.prod_mul_distrib, ← Fintype.prod_prod_type fun b => load μ C S (B b) V e,
    ← Fintype.prod_prod_type fun b => load μ C S (B b) V (e + p.N), Finset.card_univ, Fintype.card_fin,
    mul_comm _ (store μ C p S G (X Finset.univ) V _)] at fold
  refine (fold.mono_left ?_).mono_right (Set.mul_subset_mul_right (store_subset_unit μ hp hK hV ?_ G _))
  · exact (mul_one _).ge.trans (Set.mul_subset_mul_left (one_subset_store ..))
  · exact fun v hv => ⟨.inl hv, fun ⟨b, _, hb⟩ => hBS b (hb ▸ hv)⟩

omit [CharP K 2] [DecidableEq P] in
/-- A guess for the vector hidden from `b` is verified by the player `p₀`. -/
theorem red_load_guess {lam : ℕ} (hK : Fintype.card K ≤ 2 ^ lam) {S : Set P} {b p₀ : P} (hp₀ : p₀ ∈ S \ {b}) (e : ℕ) :
    Red (load μ C S b V e) (μ.atom (C p₀).toSubmodule * μ.atom (C b).toSubmodule) (lam * V) 1 := by
  refine .iUnion fun β => .iUnion fun hβ => ?_
  have guess := μ.red_guess hK (C b).toSubmodule fun i => known_le C hp₀ (hβ i)
  rw [Fintype.card_fin] at guess
  exact guess.mono_left (μ.atom_mono (mul_le_mul_right (aff_pow_le_toSubmodule (mem_alg β) e) _))

theorem red_level (hp : p.Valid) (hK : Fintype.card K = 2 ^ p.lam) (hV : 1 ≤ V) (hV' : V ≤ p.Vmax) {S₀ : Set P}
    {B : Fin p.m × Fin p.q → P} (hB : Function.Injective B) (hBS : ∀ b, B b ∉ S₀) {J : Type} [Fintype J]
    (hJ : Fintype.card J ≤ p.u) {G : J → Finset P} (hG : ∀ σ, ↑(G σ) ⊆ S₀) (hg : ∀ σ, (G σ).card ≤ p.g) {p₀ : P}
    (hp₀ : p₀ ∈ S₀) :
    Red (∏ σ, ∏ s, unit μ C (S₀ ∪ Set.range B) (G σ ∪ Finset.univ.image fun j => B (s, j)) V)
      ((∏ σ, unit μ C S₀ (G σ) (p.γ * V)) * μ.atom (C p₀).toSubmodule * ∏ b, μ.atom (C (B b)).toSubmodule)
      (Fintype.card J * (p.m * p.c₁) + p.m * p.q * (p.lam * V)) (Fintype.card J * (p.m * p.σ₁) + 2 * (p.m * p.q)) := by
  classical
  set S := S₀ ∪ Set.range B
  -- the groups are handled one at a time
  have fold := Red.fold (s := Finset.univ)
    (A := fun σ => ∏ s, unit μ C S (G σ ∪ Finset.univ.image fun j => B (s, j)) V)
    (B := fun σ => unit μ C S₀ (G σ) (p.γ * V)) (T := fun t => ∏ b, load μ C S (B b) V (t.card * p.N))
    (c := p.m * p.c₁) (σ := p.m * p.σ₁) fun t _ σ _ hσ => by
      rw [Finset.card_insert_of_notMem hσ, add_one_mul]
      exact red_group μ hp hK hV hV' hB hBS (hG σ) (hg σ)
        ((Nat.mul_le_mul_right _ (t.card_le_univ.trans hJ)).trans_lt hp.load_lt)
  -- guess the vectors of the new players, and multiply the indicators
  have guess := Red.prod (s := Finset.univ) fun b _ =>
    red_load_guess μ (C := C) (V := V) (S := S) (b := B b) hK.le ⟨.inl hp₀, fun h => hBS b (h ▸ hp₀)⟩
      (Fintype.card J * p.N)
  have collect := ((μ.red_prod Finset.univ fun _ : Fin p.m × Fin p.q => (C p₀).toSubmodule).mono_right
    (μ.atom_mono (prod_le_toSubmodule fun _ _ => le_rfl))).mul_right (∏ b, μ.atom (C (B b)).toSubmodule)
  rw [Finset.prod_mul_distrib] at guess
  have start : 1 ⊆ ∏ b, load μ C S (B b) V ((∅ : Finset J).card * p.N) :=
    Finset.one_le_prod fun _ _ => one_subset_load ..
  rw [mul_assoc]
  refine ((fold.trans ((guess.trans collect).mul_left _)).mono_left
    ((mul_one _).ge.trans (Set.mul_subset_mul_left start))).mono (by simp) ?_
  simp [two_mul]

end Pke.Keys.Forehead
