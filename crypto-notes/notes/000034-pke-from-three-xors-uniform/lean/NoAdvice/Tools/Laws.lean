import NoAdvice.Circuits.Carry
import NoAdvice.Circuits.HardGates
import NoAdvice.Tools.GeneratorAtCut
import NoAdvice.Tools.Rows

/-! # From the three objects to rows and the quadratic generator

The weak function and the hint problem give hard runs. Together with the pads, hard runs give the rows, and all three
give the quadratic generator. What is left to do here is to check that the sizes fit. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Pke.Schemes

private theorem pow_le {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {n u w D y lam : α → ℕ}

/-! ## Hard runs -/

/-- A hint problem with shallow labels is padded to exactly N hidden bits. Every bit of a label then has a branching
program in the hidden bits, about eight times as large as that of f. -/
theorem HasLabels.padded {κ π M N B : α → ℕ} {f : ∀ a, V (κ a) → V (π a) → F2} (labels : HasLabels e f M)
    (prog : UProg e (fun a (p : V (κ a) × V (π a)) => f a p.1 p.2) B) (hκ : PTime e κ) (hN : PTime e N)
    (room : ∀ a, M a ≤ N a) :
    ∃ (R : α → Type) (_ : ∀ a, Coded (R a)) (ψ : ∀ a, R a × V (N a) → Fin (N a) → V (κ a)) (v₀ : ∀ a, Fin (N a)),
      HardOnAverage e ψ v₀ ∧ PTime e v₀ ∧ PTime (ext e fun a => R a × V (N a)) (fun s => ψ s.1 s.2) ∧
      UProgs (ext e R) (fun ρ c => ψ ρ.1 (ρ.2, c)) fun ρ => 1 + (8 * B ρ.1 + 33) := by
  obtain ⟨Q, I, _, _, _, _, φ, v₀, hQ, hI, hv, few, shallow, hard⟩ := labels
  have nonempty (a) : Nonempty (I a) := ⟨v₀ a⟩
  obtain ⟨σ, back, hσ, hback, inv⟩ := hI.exists_retraction (.fin hN) fun a => by simpa using (few a).2.trans (room a)
  let ψ (a) (s : (Q a → F2) × V (N a)) (v) (j) :=
    (if σ a (back a v) = v then 1 else 0) * φ a (s.1, fun i => s.2 (σ a i)) (back a v) j
  have same (a ρ c) : ψ a (ρ, spread (σ a) c) = spread (σ a) (φ a (ρ, c)) := funext₂ fun v j => by
    rw [spread_eq (inv a)]
    by_cases h : σ a (back a v) = v <;> simp [ψ, h, spread_apply (Function.LeftInverse.injective (inv a))]
  replace hard := hard.rename ψ (fun _ ρ => ρ) σ back (fun _ L => L) inv (fun _ => law_id) same hv hσ hback
  have bit : UProg (ext (ext e fun a => Q a → F2) fun ρ => Fin (N ρ.1) × Fin (κ ρ.1))
      (fun o c => ψ o.1.1 (o.1.2, c) o.2.1 o.2.2) fun o => 1 + (8 * B o.1.1 + 33) := by
    have label := (shallow.uProg (prog.pull _ ptree_ext) (by ptime)).pull
      (e' := ext (ext e fun a => Q a → F2) fun ρ => Fin (N ρ.1) × Fin (κ ρ.1))
      (fun o => ⟨o.1.1, back o.1.1 o.2.1, o.2.2⟩) (by ptree)
    have moved := label.comp_affine (f := fun o (c : V (N o.1.1)) => (o.1.2, fun i => c (σ o.1.1 i)))
      (by ptime) (by ptime)
    exact UProg.mul (UAffine.uProg (by ptime)) moved
  have value := (bit.pull _ (ptree_ext (ι := fun o => V (N o.1.1)))).ptime (by ptime) PTime.var
  clear_value ψ
  refine ⟨fun a => Q a → F2, inferInstance, ψ, _, hard, by ptime, ?_, ?_⟩
  · exact .lam (by ptime) (.lam (by ptime) value⟪fun j => ⟨⟨⟨j.1.1.1, j.1.1.2.1⟩, j.1.2, j.2⟩, j.1.1.2.2⟩⟫)
  · exact bit.pull (e' := ext (ext e fun a => Q a → F2) fun ρ => Idx (Fin (N ρ.1) → V (κ ρ.1)))
      (fun p => ⟨p.1, p.2.1, p.2.2.1⟩) (PTree.self.fst.node (PTree.self.snd.fst.node PTree.self.snd.snd.fst))

/-- The weak function and the hint problem give hard runs, with 2^u hidden bits and 2^(8u) gates for each item. -/
theorem hasRuns (fn : HasFunction e n w D) (hint : HasHint e y) (hn : PTime e fun a => 2 ^ n a)
    (hu : PTime e fun a => 2 ^ u a) (room : ∀ a, 1 ≤ y a ∧ w a ≤ y a ∧ 24 * y a ≤ u a ∧ u a ≤ n a) :
    HasRuns e (fun a => Fin (n a)) (fun a => Fin (2 ^ u a)) (fun a => Fin (2 ^ (8 * u a))) fun a => 2 ^ n a := by
  obtain ⟨κ, π, f, hκ, hπ, small, -, prog, secure⟩ := fn
  have labels := hasLabels hint secure ((prog.pull _ ptree_ext).ptime (by ptime) .var) hκ hπ (listed_points hn) fun a =>
    have le := pow_le (room a).2.1
    ⟨(room a).1, (small a).1.trans le, (small a).2.trans le, by have := room a; omega⟩
  obtain ⟨R, _, ψ, v₀, hard, hv, time, progs⟩ := labels.padded prog hκ hu fun a => pow_le (room a).2.2.1
  -- The program of an item has size at most 2^u, there are enough gates for it, and f has enough points.
  have size (a) : 8 * (2 ^ w a * (κ a * (1 + (8 * 2 ^ w a + 33)) + 1)) + 13 ≤ 2 ^ u a := by
    have two : 2 ≤ 2 ^ y a := pow_le (room a).1
    have h₁ := pow_le (room a).2.1
    have h₂ := (small a).1.trans h₁
    refine le_trans ?_ (pow_le (room a).2.2.1)
    rw [mul_comm 24, pow_mul]
    generalize 2 ^ y a = Y, 2 ^ w a = K at two h₁ h₂ ⊢
    monomial_bound two
  have gates (a) : (2 ^ u a + 1) * (Fintype.card (Fin (2 ^ u a)) + 1) ≤ Fintype.card (Fin (2 ^ (8 * u a))) := by
    have two : 2 ≤ 2 ^ u a := pow_le (i := 1) (by have := room a; omega)
    rw [Fintype.card_fin, Fintype.card_fin, mul_comm 8, pow_mul]
    generalize 2 ^ u a = Y at two ⊢
    monomial_bound two
  have points (a) {N : ℕ} (le : N ≤ 2 ^ n a) : N * (8 * 2 ^ n a) ≤ 2 ^ (4 * n a + 3) :=
    (Nat.mul_le_mul_right _ le).trans (le_of_eq_of_le (by ring) (pow_le (show 2 * n a + 3 ≤ 4 * n a + 3 by omega)))
  have cube : Unif.Listed e fun a => V (n a) :=
    .cube (((PTime.const 2).log hn).congr fun _ => (Nat.log_pow one_lt_two _).symm) hn.pbound
  intro α' _ e' χ hχ Car _ _ win pair hwin hpair items
  have code := hχ.code
  have hZ := cube.pull χ code
  have function := (secure.extend hχ).fewer (A' := fun a => Address (Fin (n (χ a))) (Car a))
    ((listed_points hn).pull χ code) (hwin.listed.prod ((Unif.Listed.const _).prod hZ))
    fun a => by simpa using points (χ a) (items a)
  obtain ⟨rank, hrank, runs⟩ := hardRuns_of_labels (Jx := fun a => Fin (2 ^ (8 * u (χ a))))
    (T := fun a => 1 + (8 * 2 ^ w (χ a) + 33)) (hard.extend hχ) function (prog.pull χ code)
    (progs.pull (fun ρ : Σ a, R (χ a) => ⟨χ ρ.1, ρ.2⟩) (code.ext_map R))
    (time.pull (fun s : Σ a, R (χ a) × V (2 ^ u (χ a)) => ⟨χ s.1, s.2⟩) (code.ext_map fun a => R a × V (2 ^ u a)))
    win pair (fun a => size (χ a)) (fun a => gates (χ a)) hZ (.fin (hu.pull χ code))
    (.fin ((hu.two_pow_mul 8).pull χ code)) (hκ.pull χ code) (hu.pull χ code) (hv.pull χ code) hwin hpair
  exact ⟨rank, _, hrank, hv.pull χ code, runs⟩

/-! ## The trees of the scheme -/

variable {ka m k : ℕ}

/-- On a tree with N ≤ 2^(2u) nodes, both reductions have at most 2^n items. -/
theorem items_le (B : Base ka m) {N : ℕ} (le : N ≤ 2 ^ (2 * B.u)) :
    2 ^ B.u * 2 ^ B.u * N ≤ 2 ^ B.n ∧ 2 ^ B.u * 2 ^ B.u * (2 * (N * N)) ≤ 2 ^ B.n := by
  have short := B.fit.short
  have chunk := B.fit.chunk
  have := Nat.le_mul_of_pos_left (B.ω * B.z) B.ωp
  have two : 2 ≤ 2 ^ B.u := pow_le (i := 1) (by unfold Base.u; omega)
  have all : (2 ^ B.u) ^ 7 ≤ 2 ^ B.n := (pow_mul ..).ge.trans (pow_le (by unfold Base.u; omega))
  rw [mul_comm, pow_mul] at le
  generalize 2 ^ B.u = Y at two all le ⊢
  constructor <;> refine le_trans ?_ all <;> monomial_bound two

omit [HasInput α] in
theorem ptime_keyLen {Nd X J : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)]
    [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Fintype (J a)]
    {σ : ∀ a, System (Nd a) (C a) (X a)} {d : α → ℕ} (h : USystem e σ) (hd : PTime e d) (hlam : PTime e lam) :
    PTime e fun a => ((σ a).padTree (J a) (d a) (lam a)).keyLen := by
  have depth := h.depth
  have := depth.listed
  dsimp only [System.padTree]
  ptime

/-- **Rows and the quadratic generator from the three objects** (Proposition 18.7). Given secure pads on the tree B, the
weak function and the hint problem, every computed set system on B has secure pads and rows, and a secure quadratic
generator at every cut. -/
theorem baseLaws {B : α → Base ka m} (hB : UBase e B) (hlam : PTime e lam) (pads : TreePads e B k lam)
    (fn : HasFunction e (fun a => (B a).n) w D) (hint : HasHint e y)
    (room : ∀ a, 1 ≤ y a ∧ w a ≤ y a ∧ 24 * y a ≤ (B a).u) : BaseLaws e B k lam := by
  intro α' _ e' φ hφ C _ label col hσ
  let σ (a) := Shape.system (B (φ a)).floor (label a) (col a)
  have runs := HasRuns.pull
    (hasRuns fn hint hB.points hB.chunks fun a => ⟨(room a).1, (room a).2.1, (room a).2.2, (B a).u_le⟩) hφ
  have items (a d) := items_le (B (φ a))
    ((σ a).card_padTree_node (B (φ a)).fit.card_node (B (φ a)).fit.card_index d (lam (φ a)))
  -- Pads and hard runs give the rows, at every depth.
  have tools : SystemTools e' σ (fun a => (B (φ a)).Index) (fun a => Fin (2 ^ (B (φ a)).u))
      (fun a => Fin (2 ^ (8 * (B (φ a)).u))) (fun a => lam (φ a)) fun a => 4 * (k * (B (φ a)).u) := by
    intro α'' _ e'' ψ hψ d hd le
    have both := hψ.trans hφ
    have base := hB.pull _ both.code
    have system := hσ.pull _ hψ.code
    have on : PadsOn e'' (fun a => (σ (ψ a)).padTree (B (φ (ψ a))).Index (d a) (lam (φ (ψ a))))
        fun a => 4 * (k * (B (φ (ψ a))).u) :=
      ⟨.cube base.n base.points.pbound, uPadTree_padTree system base.index hd,
        ptime_keyLen system hd (hlam.pull _ both.code), (base.chunks.two_pow_mul k).two_pow_mul 4,
        pads both _ _ system hd le⟩
    refine ⟨on, treeRows on (runs.pull hψ) (.fin base.chunks) (.fin (base.chunks.two_pow_mul 8)) fun a => ?_⟩
    simpa only [Fintype.card_prod, Fintype.card_fin] using (items (ψ a) (d a)).1
  -- Together they give the generator.
  refine ⟨tools, fun top Φ Sr hΛ hΦ hSr small => tools.secureLaw runs hσ hΛ hΦ hSr top (fun a => ?_) (fun a => ?_)
    fun a => ?_⟩
  · have depth := Nat.mul_pos (Nat.mul_pos two_pos (Nat.zero_lt_of_lt (B (φ a)).fit.blocks)) (B (φ a)).τ.steps_pos
    exact ⟨⟨(σ a).root, depth⟩, Classical.arbitrary _⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin] using (items a (σ a).last).2
  · refine (pow_le_pow_mul (small a).2 _).trans (pow_le ((mul_comm ..).trans_le ?_))
    exact (Nat.mul_le_mul_right _ ((Φ a).le_len.trans (small a).1)).trans (Nat.le_mul_of_pos_left _ (by omega))

end NoAdvice
