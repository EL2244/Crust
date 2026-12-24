import MinRankToLPN.Factors.AddMode
import MinRankToLPN.Factors.Extension

/-!
# Adding a factor: the hybrid argument (Sections 10.3 and 10.6)

The induction carries a supply of spare forms, which look uniform and vanish at the secrets. A stage uses some of them as the linear
forms of its pads. The others go into a key, which gives the bilinear forms of the pads and the next supply. No secret is used in
building the new tables, and they are an affine function of the old tensors and forms.
-/

noncomputable section
namespace MinRankToLPN.Factors
open Complexity PlainMinRank Module
open Fintype (card)

variable {K I B S R ι : Type} [Field K] [Algebra F2 K] [Finite K] [Fintype I] [Fintype B] [Fintype S] [Fintype R] [Fintype ι]
  {g r r' copies u f n v w w' : ℕ} {𝒟 : Tests} {ε ε' δ : ℝ}

/-- The attacker sees a function of the factors, the tensors and the spare forms. -/
def view {V : Type} (leak : (Fin copies → Fin (g + 1) → Fin r → B → S → I → K) → V)
    (x : (Fin copies → Table K g r I B S) × ((Fin (g + 1) → I) → ι → F2)) :=
  (leak fun j => (x.1 j).factor, (fun j => (x.1 j).tensor), x.2)

variable (K I B S ι) in
/-- `HasTables`, with spare forms that are indexed by `ι`. -/
def HasStage (g r copies v w : ℕ) (𝒟 : Tests) (ε : ℝ) : Prop :=
  ∃ (real : Law ((Fin copies → Table K g r I B S) × ((Fin (g + 1) → I) → ι → F2))) (ideal : Law (Table K g r I B S)),
    (∀ x ∈ real.support, VanishTogether x.1 x.2 v w ∧ ∀ j, ∀ u ≠ 0, ∀ ι a ℓ i, IsBit ((x.1 j).factor u ι a ℓ i)) ∧
    𝒟.Near ε (ideal.map Table.tensor) (unif _) ∧
    ∀ (V : Type) [AddCommGroup V] (leak : _ → V),
      𝒟.Near ε (real.map (view leak)) ((ideal.iid _).bind fun T => law fun W => view leak (T, W))

theorem HasStage.mono (h : HasStage K I B S ι g r copies v w 𝒟 ε) (le : ε ≤ ε') (hw : w ≤ w') :
    HasStage K I B S ι g r copies v w' 𝒟 ε' :=
  let ⟨real, ideal, good, near, joint⟩ := h
  ⟨real, ideal, fun x hx => (good x hx).imp_left fun ⟨V, J, large, hJ, h⟩ => ⟨V, J, large, hJ.trans hw, h⟩, near.mono le,
    fun V _ leak => (joint V leak).mono le⟩

theorem HasStage.hasTables (h : HasStage K I B S ι g r copies v w 𝒟 ε) (small : w ≤ card I) :
    HasTables K I B S 𝒟 ε g r copies v w := by
  obtain ⟨real, ideal, good, near, joint⟩ := h
  refine ⟨real.map Prod.fst, ideal, fun T hT => ?_, near, fun V _ leak => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hT
    exact (good x hx).imp_left (·.shareSecrets small)
  · exact ((joint V leak).map fun x => (x.1, x.2.1)).congr rfl ((ideal.iid _).bind_congr fun T =>
      (unif ((Fin (g + 1) → I) → ι → F2)).bind_const (.pure (leak fun j => (T j).factor, fun j => (T j).tensor)))

/-- A uniform tensor with one mode is a product of one factor. -/
theorem hasStage_zero (pos : 0 < r) (room : v + card ι ≤ card I) : HasStage K I B S ι 0 r copies v 0 𝒟 0 := by
  let table (T : (Fin 1 → I) → (Fin 1 → B) × S → K) : Table K 0 r I B S :=
    ⟨T, fun _ k b ℓ i => if k = ⟨0, pos⟩ then T (fun _ => i) (fun _ => b, ℓ) else 0⟩
  have exact T : error (table T) = 0 := by
    funext i c
    have const {α : Type} (a : Fin 1 → α) : (fun _ => a 0) = a := funext fun u => congrArg a (Subsingleton.elim _ _)
    simp [error, table, const, F2.module_add_self]
  refine ⟨((law table).iid _).prod (unif _), law table, fun x hx => ⟨?_, fun _ u hu => (hu (Fin.ext (by omega))).elim⟩,
    .of_eq le_rfl rfl, fun _ _ _ => .of_eq le_rfl rfl⟩
  obtain ⟨Z, hZ, zeros⟩ := exists_zeros fun i => x.2 fun _ => i
  refine ⟨fun _ => Z, ⊥, fun _ => Nat.le_of_add_le_add_right (room.trans hZ), by simp, fun y hy => ?_, fun j c y _ => ?_⟩
  · rw [← zeros _ (hy 0), codeword, ← (Equiv.funUnique (Fin 1) I).symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • _) (Fin.prod_univ_one _)
  · obtain ⟨T, hT⟩ := mem_support_law.1 (Law.mem_support_pi.1 (Law.mem_support_prod.1 hx).1 j)
    rw [residue, ← hT, exact]
    exact (codeword_zero_left (V := I → K) (outer y)).symm ▸ zero_mem _

/-- A list of forms is shared out: some for each copy, and the rest. -/
def share {X C U ι M : Type} : (X → (C × U) ⊕ ι → M) ≃ (C → X → U → M) × (X → ι → M) where
  toFun W := (fun j i k => W i (.inl (j, k)), fun i k => W i (.inr k))
  invFun W i := Sum.elim (fun k => W.1 k.1 i k.2) (W.2 i)
  left_inv W := by funext i k; cases k <;> rfl
  right_inv _ := rfl

/-- **One more factor.** Binary tables are substituted for the left factors of fresh pads, their spare forms for the linear forms, and a key for
the bilinear forms. -/
theorem HasStage.succ (old : HasStage F2 I B (S × R) ((Fin copies × Fin u) ⊕ Fin u) g r copies (v + w') w' 𝒟 ε)
    (pad : HasExtension K (Fin (g + 1) → I) (Fin (g + 1) → B) S B I R u f n w 𝒟 δ)
    (key : HasKey (Fin (g + 1) → I) I ((Fin copies × Fin f) ⊕ ι) u (v + copies * n) 𝒟 δ) (products : card R * r ≤ r') :
    HasStage K I B S ι (g + 1) r' copies v (copies * w) 𝒟 (ε + δ) := by
  obtain ⟨real, ideal, good, near, joint⟩ := old
  obtain ⟨pads, thin, padNear⟩ := pad
  obtain ⟨Ω, keys, key, keyAffine, keyNear, vanish⟩ := key
  let X := Fin (g + 1) → I
  let e : Fin r' ≃ (R × Fin r) ⊕ Fin (r' - card R * r) := Fintype.equivOfCardEq (by simp; omega)
  let spare (W : X → ι → I → F2) (i : Fin (g + 1 + 1) → I) (k : ι) := W (Fin.tail i) k (i 0)
  let next (p : Fin copies → Pad K X (Fin (g + 1) → B) S B I u f R) (T : Fin copies → Table F2 g r I B (S × R))
    (U : Fin copies → X → Fin u → F2) (W : X → (Fin copies × Fin f) ⊕ ι → I → F2) :=
    (fun j => addMode e (p j) (T j) (U j) ((share W).1 j), spare (share W).2)
  refine ⟨(pads.iid _).bind fun p => keys.bind fun ω => real.map fun x => next p x.1 (share x.2).1 (key ω (share x.2).2),
    pads.bind fun p => ideal.bind fun T => (unif _).bind fun U => law (addMode e p T U), ?secrets, ?tensor, fun V _ leak => ?joint⟩
  case secrets =>
    simp only [Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨p, hp, ω, -, x, hx, rfl⟩
    obtain ⟨V, large, exact⟩ := (good x hx).1.exact
    obtain ⟨V₀, large₀, vanish⟩ := vanish ω
    have forms y (hy : ∀ u, y u ∈ V u) {κ : Type} (pick : κ → _) : codeword (fun i k => x.2 i (pick k)) (outer y) = 0 :=
      funext fun k => by rw [codeword_at, ← codeword_at x.2, (exact y hy).1]; rfl
    have := vanishTogether_addMode e (v := v) (fun j => thin _ (Law.mem_support_pi.1 hp j)) (T := x.1) (U := (share x.2).1)
      (P := (share (key ω (share x.2).2)).1) (W := (share (key ω (share x.2).2)).2) (V₀ := V₀) (by simpa using large₀) large
      (fun y hy j => ⟨forms y hy _, (exact y hy).2 j⟩) fun y hy y₀ h₀ => by
        have := vanish (share x.2).2 _ (forms y hy _) y₀ h₀
        simp only [codeword_at] at this ⊢
        exact ⟨fun j q => this _, fun k => this _⟩
    rw [Fintype.card_fin] at this
    exact ⟨this, fun j u hu => isBit_addFactor e _ _ hu⟩
  case tensor =>
    have := (Tests.Near.bind pads fun p _ => near.process' ((unif _).prod (unif _)) (fun Υ k => p.tensor k.1 k.2 Υ)
      fun _ => p.affineIn_tensor (.const _) (.const _) (.refl _)).trans padNear
    exact near_unif_map this attach (fun _ _ => rfl) fun T =>
      ⟨fun i c i₀ => T (Fin.cons i₀ i) (Fin.cons c.2.2 c.1, c.2.1), by funext i c; simp [attach]⟩
  case joint =>
    let shown (p : Fin copies → Pad K X (Fin (g + 1) → B) S B I u f R) (Υ : Fin copies → X → (Fin (g + 1) → B) × S × R → F2)
      (U : Fin copies → X → Fin u → F2) (W : X → (Fin copies × Fin f) ⊕ ι → I → F2) :=
      (fun j => attach ((p j).tensor (U j) ((share W).1 j) (Υ j)), spare (share W).2)
    have affine {Z : Type} [AddCommGroup Z] p {Υ : Z → _} {U : Z → _} {W : Z → _} (hΥ : Affine Υ) (hU : Affine U)
        (hW : Affine W) : Affine fun z => shown p (Υ z) (U z) (W z) :=
      .pair (.pi fun j => ((p j).affineIn_tensor (hU.additive (· j) fun _ _ => rfl)
        (hW.additive (fun W => (share W).1 j) fun _ _ => rfl) (hΥ.additive (· j) fun _ _ => rfl)).additive attach fun _ _ => rfl)
        (hW.additive (fun W => spare (share W).2) fun _ _ => rfl)
    -- The old tables become independent, and the old forms uniform.
    have one := Tests.Near.bind (pads.iid _) fun p _ => .bind keys fun ω _ =>
      (joint V fun α => leak fun j => addFactor e (p j).right (α j)).map
        (fun z => (z.1, shown p z.2.1 (share z.2.2).1 (key ω (share z.2.2).2)))
        (.pair (AffineIn.refl _).fst (affine p (AffineIn.refl _).snd.fst
          ((AffineIn.refl _).snd.snd.additive share fun _ _ => rfl).fst
          (((AffineIn.refl _).snd.snd.additive share fun _ _ => rfl).snd.map (keyAffine ω))))
    -- Then the key becomes uniform.
    have two := Tests.Near.bind (pads.iid _) fun p _ => .bind (ideal.iid (Fin copies)) fun T _ => .bind (unif _) fun U _ =>
      keyNear.map (fun W => ((leak fun j => addFactor e (p j).right (T j).factor), shown p (fun j => (T j).tensor) U W))
        (.pair (.const _) (affine p (.const _) (.const _) (.refl _)))
    have uniform : law spare = unif _ := law_of_surjective (.mk' spare fun _ _ => rfl) fun W =>
      ⟨fun i k i₀ => W (Fin.cons i₀ i) k, funext fun i => congrArg W (Fin.cons_self_tail i)⟩
    refine one.trans (two.congr ((pads.iid _).bind_congr fun p => ?_) ?_)
    · refine Eq.trans ((ideal.iid _).bind_congr fun T => ?_) (Law.bind_comm (ideal.iid _) keys fun T ω =>
        law fun W => view leak (next p T (share W).1 (key ω (share W).2)))
      exact (Law.bind_comm (unif _) keys fun U ω => law fun U' => view leak (next p T U (key ω U'))).trans
        (keys.bind_congr fun ω => ((law_equiv share fun k => view leak (next p T k.1 (key ω k.2))).trans (law_prod _)).symm)
    · simp only [Law.iid, Law.pi_bind, ← law_pi_eq_pi, ← unif_pi, Law.bind_bind]
      refine Law.bind_congr _ fun p => Law.bind_congr _ fun T => Law.bind_congr _ fun U => ?_
      have : Finite (Fin copies → X → Fin f → I → F2) := inferInstance
      let result (P : Fin copies → X → Fin f → I → F2) W := view (ι := ι) leak (fun j => addMode e (p j) (T j) (U j) (P j), W)
      exact ((law_equiv share fun k => result k.1 (spare k.2)).trans (law_prod _)).trans
        (Law.bind_congr _ fun P => law_comp uniform (result P))

end MinRankToLPN.Factors
