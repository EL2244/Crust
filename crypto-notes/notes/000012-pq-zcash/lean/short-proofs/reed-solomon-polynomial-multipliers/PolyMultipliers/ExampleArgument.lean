import PolyMultipliers.ClosedInstances
import PolyMultipliers.CompilerAssembly
import PolyMultipliers.RandomOracleKnowledge
/-!
# The non-interactive argument for the running example

A concrete format for the polynomial commitment of the running example, with its grinding, the bound of
the non-interactive theorem for it, and the Merkle tree of an honest prover.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels

/-! ## Definitions -/

/-- Read a number below `2^b` as a challenge. It succeeds if the number is below `|Ch|`, so with
probability `|Ch| / 2^b`. The rest is grinding. -/
noncomputable def decodeBits (b : ℕ) (Ch : Type) [Fintype Ch] (x : Fin (2 ^ b)) : Option Ch :=
  if h : x.1 < Fintype.card Ch then some ((Fintype.equivFin Ch).symm ⟨x.1, h⟩) else none

/-- The bits of an answer after its label: 13,568 for the seeds, 135 for `ζ` and 252 for the points. -/
abbrev ExampleBits : Type := Fin (2 ^ 13568) × Fin (2 ^ 135) × Fin (2 ^ 252)

/-- What a chain query carries, each time with a nonce: nothing else (beside the root); the response
`g`, the statement and `h`; or `g₂`. -/
inductive ExampleString (B K F : Type) [Field B] [Field K] [Field F]
  | root (nonce : ℕ)
  | response (g : Fin 1 → Unit → degreeLT K 519) (st : F × F) (h : degreeLT F 23) (nonce : ℕ)
  | second (g₂ : degreeLT B 468) (nonce : ℕ)

section
variable {B K F I : Type} [Field B] [Field K] [Field F] [Algebra B K] [Algebra B F] [Fintype K]
  [Fintype I]

/-- The multipliers: powers in the basis `Xb`. -/
noncomputable def exampleSeeds (Xb : Fin 106 → K[X]) (χ : Fin 1 × Fin 106 → K × K) (a : Fin 1)
    (i : Fin 211) : K[X] := ∑ j, C ((χ (a, j)).1 * (χ (a, j)).2 ^ (i : ℕ)) * Xb j

/-- The opening at a point `st.1` to the value `st.2`, by a second polynomial in the product form. -/
noncomputable def exampleOpening (σ : Split B B I 18) (Z : Finset F) (st : F × F) :
    Proto (Final (Fin 211 × Unit) B) :=
  second (.done st) (fun st => {h | h.eval (aeval st.1 σ.sg) = st.2}) 23 (127 / #Z) Z 468
    (fun st ζ p => ∑ u, aeval st.1 (σ.b u : B[X]) * aeval ζ (σ.cmp p u))
    fun st ζ i => aeval σ.sg (rep B ζ (st.1 ^ (414 * i.1 : ℕ)))

/-- The clear part of the protocol, with errors `2^-141`, `127/|Z|` and `2^-108`. -/
noncomputable abbrev exampleClear (K : Type) [Field K] [Fintype K] (σ : Split B B I 18) (Z : Finset F)
    (Dom : Finset B) :=
  clear K 1 519 (1 / 2 ^ 141) (fun (_ : Fin 1 × Fin 106 → K × K) st => exampleOpening σ Z st)
    (1 / 2 ^ 108) (Fin 13 → Dom)

/-- The format: each message is read from the string of its round, each challenge from its bits. -/
noncomputable def exampleFormat {Lab : Type} (σ : Split B B I 18) (Z : Finset F) (Dom : Finset B) :
    (exampleClear K σ Z Dom).Format (ExampleString B K F) (Lab × ExampleBits) :=
  (fun a => decodeBits 13568 _ a.2.1, fun _ =>
  (fun s => match s with | .response g _ _ _ => some g | _ => none, fun _ =>
  (fun s => match s with | .response _ st _ _ => some st | _ => none, fun _ =>
  (fun s => match s with | .response _ _ h _ => some h | _ => none, fun _ =>
  (fun a => decodeBits 135 _ a.2.2.1, fun _ =>
  (fun s => match s with | .second g₂ _ => some g₂ | _ => none, fun _ =>
  (fun a => decodeBits 252 _ a.2.2.2, fun _ => ())))))))

/-- A column: the offset and the 211 rows at one point. -/
abbrev ExampleColumn (B K : Type) : Type := (Fin 1 → Unit → K) × (Fin 211 → Unit → B)

/-- The query list holds a proof with this root and transcript that the verifier accepts. -/
def ExampleAccepts {Lab : Type} (σ : Split B B I 18) (Z : Finset F) {Dom : Finset B}
    (Xb : Fin 106 → K[X]) (path : Dom → List Bool)
    (log : Log (ExampleColumn B K) Lab ExampleBits (ExampleString B K F)) (root : Lab)
    (tr : Transcript K B (Fin 211) Unit (Fin 1 × Fin 106 → K × K) (Fin 13 → Dom) (F × F) 1 519) : Prop :=
  Accepts log ⟨_, exampleFormat σ Z Dom⟩ path (fun tr => Set.range tr.q)
    (fun tr cols => (tr.state (exampleSeeds Xb) Prod.fst Prod.snd cols).accepts (Set.range tr.q)) root tr

/-- The long polynomial with components `f` has the value `st.2` at `st.1`. -/
def ExampleValue (σ : Split B B I 18) (st : F × F) (f : Table B ((Fin 211 × Unit) × I) 23) : Prop :=
  ∑ i, st.1 ^ (414 * i.1 : ℕ) * aeval st.1 (σ.asm fun u => f (i, u)) = st.2
end

/-! ## Soundness -/

lemma decodeBits_prob {b : ℕ} {Ch A : Type} [Fintype Ch] [Fintype A] (c : Ch) :
    Pr (fun a : A × Fin (2 ^ b) => decodeBits b Ch a.2 = some c) ≤
      ((Fintype.card Ch / 2 ^ b : ℝ≥0) : ℝ) / Fintype.card Ch := by
  have hc : (0 : ℝ) < Fintype.card Ch := by exact_mod_cast Fintype.card_pos_iff.2 ⟨c⟩
  have e : ((Fintype.card Ch / 2 ^ b : ℝ≥0) : ℝ) / Fintype.card Ch = 1 / 2 ^ b := by
    push_cast; field_simp
  rw [e]
  refine Pr_prod_le' (by positivity) fun _ => ?_
  refine (Pr_le_of_card (n := 1) (card_le_one.2 fun x hx y hy => ?_)).trans (by simp)
  simp only [mem_filter, mem_univ, true_and, decodeBits] at hx hy
  split_ifs at hx hy
  have := (Fintype.equivFin Ch).symm.injective ((Option.some.inj hx).trans (Option.some.inj hy).symm)
  exact Fin.ext (Fin.mk.inj this)

lemma decodeBits_success {b : ℕ} {Ch : Type} [Fintype Ch] (h : Fintype.card Ch ≤ 2 ^ b) :
    Pr (fun x => (decodeBits b Ch x).isSome) = Fintype.card Ch / 2 ^ b := by
  rw [Pr_congr (F := fun x : Fin (2 ^ b) => x.1 < Fintype.card Ch) fun x => by
    unfold decodeBits; split_ifs with hx <;> simp [hx]]
  unfold Pr
  congr 1
  · norm_cast; convert (Fin.card_filter_val_lt (n := 2 ^ b)).trans (min_eq_right h)
  · simp

section
variable {B K F I Lab : Type} [Field B] [Field K] [Field F] [Algebra B K] [Algebra B F] [Fintype K]
  [Fintype I] [Fintype Lab] {Dom : Finset B}

lemma exampleFormat_ground (hK : Fintype.card K = 2 ^ 64) (hn : #Dom = 230685) (σ : Split B B I 18)
    (Z : Finset F) : Proto.Ground (1 / 2 ^ 128) _ (exampleFormat (K := K) (Lab := Lab) σ Z Dom) := by
  refine ⟨⟨Fintype.card (Fin 1 × Fin 106 → K × K) / 2 ^ 13568, ?_, fun c => ?_⟩, fun χ g st h =>
    ⟨⟨Fintype.card Z / 2 ^ 135, ?_, fun c => ?_⟩, fun ζ g₂ =>
      ⟨⟨Fintype.card (Fin 13 → Dom) / 2 ^ 252, ?_, fun c => ?_⟩, fun _ => trivial⟩⟩⟩
  · have : Fintype.card (Fin 1 × Fin 106 → K × K) = 2 ^ 13568 := by
      rw [Fintype.card_fun, Fintype.card_prod K, hK, ← pow_add, ← pow_mul]; simp
    rw [this, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
    push_cast; norm_num
  · let e : (Lab × Fin (2 ^ 135) × Fin (2 ^ 252)) × Fin (2 ^ 13568) ≃ Lab × ExampleBits :=
      ⟨fun a => (a.1.1, a.2, a.1.2), fun a => ((a.1, a.2.2), a.2.1), fun _ => rfl, fun _ => rfl⟩
    exact (Pr_equiv e _).symm.trans_le (decodeBits_prob c)
  · rw [Fintype.card_coe]
    push_cast
    rcases eq_or_ne (#Z : ℝ) 0 with h0 | h0
    · rw [h0]; simp
    · field_simp; norm_num
  · let e : (Lab × Fin (2 ^ 13568) × Fin (2 ^ 252)) × Fin (2 ^ 135) ≃ Lab × ExampleBits :=
      ⟨fun a => (a.1.1, a.1.2.1, a.2, a.1.2.2), fun a => ((a.1, a.2.1, a.2.2.2), a.2.2.1),
        fun _ => rfl, fun _ => rfl⟩
    exact (Pr_equiv e _).symm.trans_le (decodeBits_prob c)
  · rw [Fintype.card_fun, Fintype.card_coe, hn, Fintype.card_fin]
    push_cast; norm_num
  · let e : (Lab × Fin (2 ^ 13568) × Fin (2 ^ 135)) × Fin (2 ^ 252) ≃ Lab × ExampleBits :=
      ⟨fun a => (a.1.1, a.1.2.1, a.1.2.2, a.2), fun a => ((a.1, a.2.1, a.2.2.1), a.2.2.2),
        fun _ => rfl, fun _ => rfl⟩
    exact (Pr_equiv e _).symm.trans_le (decodeBits_prob c)

theorem example_argument_sound (hK : Fintype.card K = 2 ^ 64) (hF : finrank B F = 4)
    (hn : #Dom = 230685) (hL : Fintype.card Lab = 2 ^ 256) (σ : Split B B I 18) {Xb : Fin 106 → K[X]}
    (hX : IsBasis Xb) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    (A : Solver 414 105 Dom (Fin 211) Unit) (pr : Projection B 23) (path : Dom → List Bool)
    {Inp : Type} [Fintype Inp] (tag : Inp → Query (ExampleColumn B K) Lab (ExampleString B K F))
    {n : ℕ} {adv : Prog Inp (Lab × ExampleBits)} (hq : adv.Bound n) :
    letI : Inhabited (ExampleColumn B K) := ⟨0⟩
    Pr (fun H : Inp → Lab × ExampleBits =>
      let log := adv.run tag H []
      ∃ root tr, ExampleAccepts σ Z Xb path log root tr ∧
        let p := tr.state (exampleSeeds Xb) Prod.fst Prod.snd (descent log path root)
        ¬ ExampleValue σ tr.st fun j => pr.pr (σ.cmpRat (A.fracs p.U p.S j.1) j.2)) ≤
      n / 2 ^ 128 + 3 * n ^ 2 / 2 ^ 257 := by
  letI : Inhabited (ExampleColumn B K) := ⟨0⟩
  have := compile_oracle (example_closed hK hF hn σ hX hZ A pr) (Col := ExampleColumn B K) Prod.fst
    Prod.snd (fun _ => trivial) (exampleFormat σ Z Dom) (exampleFormat_ground hK hn σ Z) path tag hq
  refine le_trans (Pr_mono fun H ⟨root, tr, h1, h2⟩ => ⟨root, tr, h1, fun ⟨w, hw, h3⟩ => h2 (by cases hw; exact h3)⟩)
    (this.trans (le_of_eq (by
      rw [hL, Nat.cast_pow, Nat.cast_ofNat, pow_succ' (2 : ℝ) 256, mul_one_div])))
end

/-! ## The tree of an honest prover -/
section
variable {Col Lab Ext Str : Type} (G : Query Col Lab Str → Lab × Ext)

/-- The label of the tree of height `n`, at depth `d`, with the column `c p` at the end of path `p`. -/
def treeLabel : ℕ → ℕ → (List Bool → Col) → Lab
  | 0, _, c => (G (.leaf (c []))).1
  | n + 1, d, c => (G (.node d (treeLabel n (d + 1) fun p => c (false :: p))
      (treeLabel n (d + 1) fun p => c (true :: p)))).1

lemma tree_path (p : List Bool) : ∀ (d : ℕ) (c : List Bool → Col), ∃ l : Log Col Lab Ext Str,
    l.length = p.length + 1 ∧ (∀ e ∈ l, e.2 = G e.1) ∧
      ∀ log, l ⊆ log → Path log d (treeLabel G p.length d c) p (c p) := by
  induction p with
  | nil => exact fun d c => ⟨[(.leaf (c []), G (.leaf (c [])))], rfl, by simp, fun log h => .leaf (h (by simp))⟩
  | cons b p ih =>
    intro d c
    obtain ⟨l, h1, h2, h3⟩ := ih (d + 1) fun p => c (b :: p)
    refine ⟨(.node d (treeLabel G p.length (d + 1) fun p => c (false :: p))
      (treeLabel G p.length (d + 1) fun p => c (true :: p)), G (.node d
      (treeLabel G p.length (d + 1) fun p => c (false :: p))
      (treeLabel G p.length (d + 1) fun p => c (true :: p)))) :: l, by simp [h1], ?_, fun log h => ?_⟩
    · rintro e (_ | ⟨_, he⟩)
      · rfl
      · exact h2 e he
    · refine .node (h (List.mem_cons_self ..)) ?_
      have := h3 log fun e he => h (List.mem_cons_of_mem _ he)
      cases b <;> exact this
end
end PolyMultLevels
