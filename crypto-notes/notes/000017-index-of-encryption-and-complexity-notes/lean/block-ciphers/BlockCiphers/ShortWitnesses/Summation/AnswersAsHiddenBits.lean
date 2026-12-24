import BlockCiphers.ShortWitnesses.Summation.GarbledCiphertexts
import BlockCiphers.ShortWitnesses.Summation.PseudorandomOneTimePads

/-! One step turns a hint problem whose circuit makes queries (`Frame`) into another whose hidden bits include the
answers. Each bit of each answer gets a two-outcome ciphertext (`lock`), a garbling of it and a summation scheme
(`Release`). A solver for the new problem then finds the old hidden bits and the answers (`step`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

namespace Frame

variable {lam s W : ℕ} {δ₁ δ₂ δ₃ ε : ℝ} {Pt Pt' K A : Str} {D : Type} [Fintype D] (F : Frame lam Pt K)

/-- The index set of the bits of the answers. -/
abbrev Node : Type := F.Q.Q × Idx K

/-- The data attached to every bit of every answer: a lock for the terms of the bit, a garbling of the circuit
assembling it, and a release. -/
structure Parts (A : Str) (P : Pt' → K) (β : Idx K → Pt → D → F2) (s W : ℕ) (δ₁ δ₂ δ₃ : ℝ) : Type 1 where
  L : ∀ b : F.Node, Maker lam A P (β b.2) s δ₁
  Gb : ∀ b : F.Node,
    Garbling (fun p : (L b).Cst × (F.Q.Read b.1 → F2) => (L b).asm (p.1, F.Q.assemble b.1 p.2)) s δ₂ W
  R : ∀ b, Release ((L b).garbled (Gb b)) D s δ₃

namespace Parts

variable {F} {P : Pt' → K} {β : Idx K → Pt → D → F2} (U : F.Parts A P β s W δ₁ δ₂ δ₃)

/-- The pad of an entry consists of the new entry and one pad per garbled circuit. -/
abbrev Pad : Str := .of (Key lam × ∀ b, (U.R b).Call → (U.Gb b).Pd)
/-- The randomness used by the releases, the locks and the garblings. -/
abbrev Coins : Type := ∀ b, (U.R b).Ω × ((U.R b).Call → (U.L b).Ω × (U.Gb b).Ω)
/-- The coordinates after the stage is added. -/
noncomputable abbrev Coords : Coord := F.X.sum (.sigma fun b => (U.R b).X)
/-- The descriptions of the new frame. -/
abbrev Desc : Str := .of (F.D × ∀ b, (U.R b).Out)
/-- The queries of the new frame. -/
noncomputable abbrev queries : Queries U.Coords Pt' :=
  .lift (fun b => (U.R b).Q) (fun b a => .inr ⟨b, a⟩) fun _ _ h => h

/-- The input type of the new circuit. -/
abbrev Input : Type := U.Desc × (U.Coords.X → F2) × (U.queries.Q → K)

/-- The coordinates that carry the old assignment and the bits of the answers. -/
def embedding : F.X.X ⊕ F.Node → U.Coords.X := Sum.elim .inl fun b => .inr ⟨b, (U.R b).sum⟩

/-- The new instance, built from a description and the pads of the entries. -/
def view (ω : U.Coins) (d : F.D) (T : F.X.X → F2 → U.Pad) : U.Desc × U.Coords.Mat lam :=
  ((d, fun b => (U.R b).asm (ω b).1 fun c => (U.Gb b).gb ((ω b).2 c).2
      ((U.L b).cst ((ω b).2 c).1 ((U.R b).idx (ω b).1 c) ((U.R b).pay (ω b).1 c) ((U.R b).sub (ω b).1 c),
        fun a v => (T a v).2 b c)),
    Sum.elim (fun a v => (T a v).1) fun q => (U.R q.1).mat (ω q.1).1 q.2)

/-- The old entries, computed from the old assignment and the coordinates that hold the answers. -/
noncomputable def old (p : U.Desc × (U.Coords.X → F2)) : F.X.X → Key lam :=
  F.Γ (p.1.1, fun a => p.2 (.inl a), fun q => (bitsEquiv K).symm fun i => p.2 (U.embedding (.inr (q, i))))

/-- The frame produced by the step. -/
noncomputable def frame (pad : Key lam → U.Pad) : Frame lam Pt' K where
  D := U.Desc
  X := U.Coords
  Q := U.queries
  Γ p := let G := U.old (p.1, p.2.1)
    Sum.elim (fun a => (pad (G a)).1) fun q => (U.R q.1).op
      (fun c => (fun a => p.2.1 (.inl a), fun a => (pad (G a)).2 q.1 c), p.1.2 q.1,
        fun a => p.2.1 (.inr ⟨q.1, a⟩), fun i => p.2.2 ⟨q.1, i⟩) q.2

theorem entryShift_view (ω : U.Coins) (d : F.D) : EntryShift (U.view ω d) := by
  refine .prodMk (.prodMk (.const _) <| .pi fun b => .comp ((U.R b).shift _) <| .pi fun c => ?_) (.pi fun o => ?_)
  · exact (((U.Gb b).shift _ _).map (f := fun τ : U.Pad => τ.2 b c) (by fun_prop)).restrict Subtype.val_injective
  · cases o with
    | inl a => exact .pi fun v => .comp (.fst .id) (.entry a v)
    | inr q => exact .const _

/-- The new instance is close to a mixture of planted instances containing the assignment and the answers. -/
theorem planted {pad : Key lam → U.Pad} (hpad : Pseudorandom s ε pad) {P₀ : Pt → K}
    (hβ : ∀ i y, ∑ j, β i y j = bit i (P₀ y)) {N : ℕ} (hN : ∀ b, Fintype.card (U.R b).Call ≤ N) (h₁ : 0 ≤ δ₂ + δ₁)
    (d : F.D) (x : F.X.X → F2) (o : F.X.X ⊕ F.Node) :
    U.Coords.Planted s (2 * Fintype.card F.X.X * ε + Fintype.card F.Node * (N * (δ₂ + δ₁) + δ₃))
      (law fun p : U.Coins × F.X.Mat lam => U.view p.1 d fun a v => pad (F.X.plant (F.g P₀ d x) x p.2 a v))
      ((U.frame pad).g P) fun _ x' => x' (U.embedding o) = F.ext P₀ x o := by
  let G := F.g P₀ d x
  refine Coord.Planted.trans (Indist.law_prod (Y := fun p : U.Coins × (F.X.X → F2 → U.Pad) =>
    U.view p.1 d (F.X.plant (fun a => pad (G a)) x p.2)) fun ω => F.X.idle hpad (U.entryShift_view ω d) G x) ?_
  -- independence of the idle pads of the garbled circuits
  let Idle := ∀ b, (U.R b).Call → F.Q.Read b.1 → F2 → (U.Gb b).Pd
  let split : (F.X.X → F2 → U.Pad) →+ F.X.Mat lam × Idle := .mk'
    (fun T => (fun a v => (T a v).1, fun b c a v => (T a v).2 b c)) fun _ _ => rfl
  have unif : law split = unif _ := law_of_surjective split fun p =>
    ⟨fun a v => (p.1 a v, fun b c => Function.extend Subtype.val (p.2 b c · v) 0 a),
      Prod.ext rfl (funext₂ fun b c => funext₂ fun a v => Subtype.val_injective.extend_apply (p.2 b c · v) 0 a)⟩
  let Ω (b : F.Node) := ((U.L b).Ω × (U.Gb b).Ω) × (F.Q.Read b.1 → F2 → (U.Gb b).Pd)
  let e : U.Coins × F.X.Mat lam × Idle ≃ F.X.Mat lam × ∀ b, (U.R b).Ω × ((U.R b).Call → Ω b) :=
    ⟨fun p => (p.2.1, fun b => ((p.1 b).1, fun c => ((p.1 b).2 c, p.2.2 b c))),
      fun p => (fun b => ((p.2 b).1, fun c => ((p.2 b).2 c).1), p.1, fun b c => ((p.2 b).2 c).2),
      fun _ => rfl, fun _ => rfl⟩
  let z (b : F.Node) (a : F.Q.Read b.1) := x a
  let act (b : F.Node) (c : (U.R b).Call) (a : F.Q.Read b.1) := (pad (G a)).2 b c
  choose I hI using fun b c => (U.L b).garbled_sim (U.Gb b) (z b) (act b c)
  have later b := ((U.R b).replace (I b) (β b.2 (F.Q.assemble b.1 (z b))) (Ω := fun _ => Ω b)
    (fun c ω j a Y => (U.Gb b).gb ω.1.2 ((U.L b).cst ω.1.1 j a Y, plant₂ (act b c) (z b) ω.2)) (hI b)).mono
    (δ' := N * (δ₂ + δ₁) + δ₃) (by gcongr; exact hN b)
  have := Coord.Planted.glue (c₀ := F.X) later (F := fun o => ((d, o) : U.Desc)) (by fun_prop)
    (fun a => (pad (G a)).1) x (g' := (U.frame pad).g P) (good' := fun _ x' => x' (U.embedding o) = F.ext P₀ x o)
    fun T y hy => ?_
  · rw [← law_equiv e, ← law_comp (law_pair_unif (X := fun ω : U.Coins => ω) (Y := fun _ => split) rfl fun _ => unif)]
      at this
    refine this.congr fun p => Prod.ext (Prod.ext rfl (funext fun b => ?_)) (funext fun a => ?_)
    · refine congrArg ((U.R b).asm _) (funext fun c => congrArg (fun T => (U.Gb b).gb _ (_, T)) ?_)
      funext a v
      simp only [Coord.plant, plant₂, F.Q.read_two b.1 a, false_and, not_false_eq_true, and_true]
      exact apply_ite (fun τ : U.Pad => τ.2 b c) ..
    · cases a with
      | inl a => exact funext fun v => @apply_ite _ _ Prod.fst _ (_) _ _
      | inr q => rfl
  · have answer (b : F.Node) : y b (U.R b).sum = bit b.2 (P₀ (F.Q.point x b.1)) := by
      rw [hy b, hβ, F.Q.assemble_val]
    have old : U.old ((d, T), Sum.elim x fun p => y p.1 p.2) = G :=
      congrArg (fun w => F.Γ (d, x, w)) (funext fun q => (bitsEquiv K).symm_apply_eq.2 (funext fun i => answer (q, i)))
    refine ⟨?_, fun a _ => congrArg (fun G' : F.X.X → Key lam => (pad (G' a)).1) old, fun b a => ?_⟩
    · cases o with
      | inl a => rfl
      | inr b => exact answer b
    · simp only [g, frame, Sum.elim_inl, Sum.elim_inr, old]
      exact congrArg (fun w => (U.R b).op (_, T b, y b, w) a) (funext fun q => congrArg P (Queries.point_lift ..))

section Sizes

variable {pad : Key lam → U.Pad} {t n B T m r N g : ℕ} (hc : LocalCirc pad t) (hF : F.Small n B T)
  (hm : Fintype.card F.Node ≤ m) (hr : len Pt ≤ r) (hR : ∀ b, (U.R b).Small N g)

include hm hR in
theorem len_pad : len U.Pad ≤ lam + m * (N * W) := by
  rw [len_prod, len_pi (ι := F.Node)]
  refine Nat.add_le_add (by simp)
    ((sum_le_card_nsmul _ _ (N * W) fun b _ => ?_).trans (Nat.mul_le_mul_right _ hm))
  exact len_fun.trans_le (Nat.mul_le_mul (hR b).card_Call (U.Gb b).len_Pd)

include hc hF hm hr hR

theorem hasCirc_view (ω : U.Coins) : HasCirc (fun p : F.D × F.X.Mat lam => U.view ω p.1 fun a v => pad (p.2 a v))
    (m * (N + N * (W + r * (2 * (W * t)))) + n * (2 * (lam * t))) := by
  have entry (a v) : LocalCirc (fun p : F.D × F.X.Mat lam => pad (p.2 a v)) t := hc.comp_proj (by fun_prop)
  have pads (b c) : HasCirc (fun (p : F.D × F.X.Mat lam) (a : F.Q.Read b.1) v => (pad (p.2 a v)).2 b c)
      (r * (2 * (W * t))) := by
    refine (HasCirc.pi_const fun a : F.Q.Read b.1 => HasCirc.pi_const fun v => (IsProj.comp_local
      (g := fun τ : U.Pad => τ.2 b c) (by fun_prop) (entry a v)).hasCirc).mono ?_
    rw [ZMod.card]
    gcongr
    exacts [(F.Q.card_read _).trans hr, (U.Gb b).len_Pd]
  have new : HasCirc (fun (p : F.D × F.X.Mat lam) a v => (pad (p.2 a v)).1) (n * (2 * (lam * t))) := by
    refine (HasCirc.pi_const fun a => HasCirc.pi_const fun v => (IsProj.id.fst.comp_local (entry a v)).hasCirc).mono ?_
    simpa using Nat.mul_le_mul_right _ hF.card_X
  refine HasCirc.prodMk (((IsProj.id.fst.hasCirc (s := 0)).prodMk (HasCirc.pi_const
    (s := N + N * (W + r * (2 * (W * t)))) fun b => ?_)).mono (by rw [zero_add]; gcongr))
    (IsProj.comp_circ (g := fun Y => Sum.elim Y fun q : Σ b, (U.R b).X.X => (U.R q.1).mat (ω q.1).1 q.2)
      (by fun_prop) new)
  refine (((U.R b).shift _).hasCirc.comp (HasCirc.pi_const fun c =>
    ((U.Gb b).gb_circ _).comp (((IsProj.const _).hasCirc (s := 0)).prodMk (pads b c)))).mono ?_
  rw [zero_add]
  gcongr
  exacts [(hR b).len_Out, (hR b).card_Call]

theorem small_frame :
    (U.frame pad).Small (n + m * N) (Fintype.card F.Node * g) (T + (m * (N + N * (r * (W * t))) + n * (lam * t))) where
  card_X := by
    rw [show Fintype.card (U.frame pad).X.X = _ from Fintype.card_sum, Fintype.card_sigma]
    exact Nat.add_le_add hF.card_X
      ((sum_le_card_nsmul _ _ N fun b _ => (hR b).card_X).trans (Nat.mul_le_mul_right _ hm))
  card_Q := Fintype.card_sigma.trans_le (sum_le_card_nsmul _ _ g fun b _ => (hR b).card_Q)
  len_D := by
    have := (sum_le_card_nsmul _ (fun b => len (U.R b).Out) N fun b _ => (hR b).len_Out).trans
      (Nat.mul_le_mul_right _ hm)
    have := hF.len_D
    rw [show len (U.frame pad).D = _ from len_prod, len_pi, mul_add]
    omega
  circ := by
    have old : HasCirc (fun p : U.Input => U.old (p.1, p.2.1)) T := by
      refine hF.circ.comp_proj (.prodMk (by fun_prop) (.prodMk (by fun_prop) (.pi fun q => ?_)))
      exact (isProj_ofBits fun i => U.embedding (.inr (q, i))).comp (by fun_prop)
    have entry (a) : LocalCirc (fun p : U.Input × (F.X.X → Key lam) => pad (p.2 a)) t := hc.comp_proj (by fun_prop)
    have new : HasCirc (fun (p : U.Input × (F.X.X → Key lam)) a => (pad (p.2 a)).1) (n * (lam * t)) := by
      refine (HasCirc.pi_const fun a => (IsProj.id.fst.comp_local (entry a)).hasCirc).mono ?_
      simpa using Nat.mul_le_mul_right _ hF.card_X
    have pads (b) : HasCirc (fun (p : U.Input × (F.X.X → Key lam)) c => (fun a : F.Q.Read b.1 => p.1.2.1 (.inl a),
        fun a : F.Q.Read b.1 => (pad (p.2 a)).2 b c)) (N * (r * (W * t))) := by
      refine (HasCirc.pi_const fun c => (IsProj.hasCirc (s := 0) ?_).prodMk (HasCirc.pi_const
        fun a : F.Q.Read b.1 => (IsProj.comp_local (g := fun τ : U.Pad => τ.2 b c) (by fun_prop)
          (entry a)).hasCirc)).mono ?_
      · fun_prop
      rw [zero_add]
      gcongr
      exacts [(hR b).card_Call, (F.Q.card_read _).trans hr, (U.Gb b).len_Pd]
    have later := HasCirc.pi_const fun b => (hR b).op_circ.comp ((pads b).prodMk (IsProj.hasCirc (s := 0)
      (f := fun p : U.Input × (F.X.X → Key lam) => (p.1.1.2 b, fun a => p.1.2.1 (.inr ⟨b, a⟩), fun i => p.1.2.2 ⟨b, i⟩))
      (by fun_prop)))
    refine (old.share (IsProj.comp_circ (g := fun Y : (∀ b, (U.R b).X.X → Key lam) × (F.X.X → Key lam) =>
      Sum.elim Y.2 fun q : Σ b, (U.R b).X.X => Y.1 q.1 q.2) (by fun_prop) (later.prodMk new))).mono ?_
    rw [add_zero]
    gcongr

end Sizes

/-- The step, stated with a single bound N common to all its parts. -/
theorem step {M t n B T N g w : ℕ} (sec : Sec lam s ε M t) {P₀ : Pt → K} (hβ : ∀ i y, ∑ j, β i y j = bit i (P₀ y))
    {k : Sides} (sides : F.X.HasSides k) (locks : ∀ b, (U.L b).sg.X.HasSides k)
    (hF : F.Small n B T) (hm : Fintype.card F.Node ≤ N) (hr : len Pt ≤ N) (hR : ∀ b, (U.R b).Small N g) (hW : W ≤ N)
    (hlam : lam ≤ N) (ht : t ≤ N) (h₀ : 0 ≤ δ₂ + δ₁) (h₀' : 0 ≤ δ₃)
    (h₁ : δ₁ ≤ N * ε) (h₂ : δ₂ ≤ N * ε) (h₃ : δ₃ ≤ N * ε) (hw : (n + 2) * (2 * N ^ 5) ≤ w) (hM : w ≤ M) :
    ∃ (F' : Frame lam Pt' K) (ι : F.X.X ⊕ F.Node → F'.X.X), F'.Small (n + N ^ 2) (B * len K * g) (T + w) ∧
      F'.X.HasSides k ∧ (∀ o, o.elim (fun a => ¬F.X.one a) (fun _ => True) → ¬F'.X.one (ι o)) ∧
      ∀ o S η, S ≤ s → F'.X.Finds (F'.g P) (· (ι o)) S η → F.X.Finds (F.g P₀) (F.ext P₀ · o) (S + w) (η + w * ε) := by
  have hN : 1 ≤ N := sec.one_le.trans ht
  have pow {i : ℕ} (hi : i ≤ 5) : N ^ i ≤ N ^ 5 := Nat.pow_le_pow_right hN hi
  have low : N * (N + N * (N + N * (2 * (N * N)))) + n * (2 * (N * N)) ≤ w := by
    nlinarith [pow (i := 2) (by decide), pow (i := 3) (by decide), Nat.mul_le_mul_left n (pow (i := 2) (by decide))]
  have low' : N * (N + N * (N * (N * N))) + n * (N * N) ≤ w :=
    le_trans (le_of_add_le_left (b := N * (N * (N + N * (N * N))) + n * (N * N)) (le_of_eq (by ring))) low
  obtain ⟨pad, hpad, hc⟩ := sec.pads U.Pad ((U.len_pad hm hR).trans (le_trans
    (by calc _ ≤ N + N * (N * N) := by gcongr
          _ ≤ w := by nlinarith [pow (i := 1) (by decide), pow (i := 3) (by decide)]) hM))
  have small := U.small_frame hc hF hm hr hR
  refine ⟨U.frame pad, U.embedding, ⟨small.card_X.trans_eq (by rw [sq]), small.card_Q.trans ?_, small.len_D.trans ?_,
    small.circ.mono ?_⟩, sides.sum (.sigma fun b => (U.R b).sides (locks b)), ?_, fun o S η hS h => ?_⟩
  · rw [Fintype.card_prod, card_idx]
    gcongr
    exact hF.card_Q
  iterate 2 exact Nat.add_le_add_left (le_trans (by gcongr) low') _
  · rintro (a | b) h
    exacts [h, (U.R b).sum_two]
  · refine (Coord.Finds.of_planted (fun ω => (U.hasCirc_view hc hF hm hr hR ω).mono (le_trans (by gcongr) low))
      (fun d x => (U.planted hpad hβ (fun b => (hR b).card_Call) h₀ d x o).mono ?_) hS h)
    have count : ((2 * n + N * (N * (N + N) + N) : ℕ) : ℝ) ≤ w := Nat.cast_le.2 (by
      nlinarith [pow (i := 0) (by decide), pow (i := 2) (by decide), pow (i := 3) (by decide)])
    calc _ ≤ 2 * (n : ℝ) * ε + N * (N * (N * ε + N * ε) + N * ε) := by
          have := sec.nonneg
          gcongr
          exact hF.card_X
      _ ≤ w * ε := le_trans (le_of_eq (by push_cast; ring)) (mul_le_mul_of_nonneg_right count sec.nonneg)

end Parts

end Frame

end Pke.Kdm
