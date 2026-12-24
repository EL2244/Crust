import Reproof.ProtocolWitnesses
import Reproof.ProtocolFields
import Reproof.Instances
/-! Appendix F: Lemma F.1, Theorem F.2, and the bounds at the two-slot shape of Appendix G. -/
open Finset Classical Polynomial
set_option exponentiation.threshold 1000
noncomputable section
namespace Reproofs
open Law Protocol

/-- the same IOP for statements that are first encoded by enc -/
def IOP.comap {X X' W Ω Msg C J A : Type} (I : IOP X W Ω Msg C J A) (enc : X' → X) : IOP X' W Ω Msg C J A :=
  ⟨fun x => I.R (enc x), I.n, I.rnd, fun x => I.coins (enc x), fun x => I.msg (enc x), fun x => I.leaf (enc x),
    fun x => I.opened (enc x), fun x => I.ans (enc x), fun x => I.honest (enc x)⟩

/-- the two-slot shape; the places of the pads, the public words and q* are free, and so are p_max
and the powers of α in step 4 -/
def Protocol.TwoSlot (σ : Shape) : Prop :=
  σ.ν = 12 ∧ σ.k = 6 ∧ σ.nr = 51 ∧ σ.t = 56 ∧ σ.m = 2 ^ 12 ∧ σ.nl = 2 ∧ σ.dot 1 = false ∧ σ.dot 2 = true

/-- the powers of α that the prototype takes in step 4; its dot-product lane has no L_l -/
def Protocol.PrototypePowers (σ : Shape) : Prop :=
  σ.ea 1 = 3 ∧ σ.eb 1 = 4 ∧ σ.eL 1 = 5 ∧ σ.ea 2 = 6 ∧ σ.eb 2 = 7 ∧ σ.ep = 8

namespace ReproofResults
theorem protocol_pads (ν k nl : ℕ) :
    Fintype.card (Pad ν k nl) = 63 + 2 * (ν + 8) + (4 + 2 * nl) + 28 + 1 + 2 * k ∧
    Fintype.card (Pad 11 6 2) = 150 ∧ Fintype.card (Pad 12 6 2) = 152 := by
  have h : ∀ ν k nl, Fintype.card (Pad ν k nl) = 63 + 2 * (ν + 8) + (4 + 2 * nl) + 28 + 1 + 2 * k :=
    fun ν k nl => by
      rw [← Fintype.card_congr (proxy_equiv% (Pad ν k nl))]; simp; ring
  exact ⟨h .., h .., h ..⟩

section
variable {K F J : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] (S : Setup K F J) (P : Constraints F)

/-- Lemma F.1: step 1 is defined, and the claim of step 8 holds for all masks and challenges -/
theorem protocol_claim {x W} (h : S.Valid P x W) (μ : S.Mask) (c : ℕ → S.Ch) :
    let T := S.put μ.1 W
    let v := S.all P W c μ
    (sp F 6 ∣ S.Pi₁ P T c ∧ (S.Pi₁ P T c).natDegree ≤ 126) ∧
    S.dotp (S.fW T c) (S.Ω' P c) = S.θ P x c v.m v.s + S.dotp (nat μ.2) (S.Ξ P c) :=
  have v := S.valid_put P h μ.1
  ⟨⟨(S.skip_eval _ (S.Pi₁_deg P _ c) (fun _ => Setup.Pi₁_node v c) 0).1, S.Pi₁_deg P _ c⟩, Setup.claim8 _ c v⟩

/-- Lemma F.1: whatever x and the sent values are, the weights are Ω and Ξ -/
theorem weights_public (x c m s) :
    (S.Γ₇ P x c m s).2.2 = S.Ω P c ∧ S.Γ₈ P x c m s = (S.θ P x c m s, S.Ξ P c, 0) :=
  ⟨congrArg Prod.snd (S.Γ₇_snd P c x m s), Prod.ext rfl (S.Γ₈_snd P c x m s)⟩

/-- Lemma F.1: the supports -/
theorem protocol_supports (c : ℕ → S.Ch) :
    (∀ p, S.Ξ P c p ≠ 0 → 97 ≤ p ∧ p < 256) ∧
    (∀ q p, p < 64 ∨ (97 ≤ p ∧ p < 256) → S.Ω P c q p = 0) ∧
    S.Ω' P c 96 = S.v₁ P c * S.lam₂ c * eqn S.k (S.r'' c) S.qs :=
  ⟨fun _ h => by_contra fun n => h (S.Ξ_nil P c fun κ e => n (e ▸ S.pos_rng κ)),
    fun q _ h => S.Ω_nil P c q (by omega) (by omega), S.Ω'_star P c⟩

variable [Finite K] [Finite F]
/-- the verifier accepts the honest prover, for all masks and challenges -/
theorem protocol_complete {x W} (h : S.Valid P x W) (μ : S.Mask) (cs : List S.Ch)
    (l : cs.length = (S.iop P).n) : S.Accept P x (fed ((S.iop P).msg x W μ) cs, cs) :=
  S.complete P μ h cs l

/-- Theorem F.2: all leaves are sealed in the first round and are uniform, and (PWI) holds -/
theorem protocol_hides : (∀ j, (S.iop P).rnd j = 0) ∧
    (∀ x W j, ((S.iop P).coins x W).map (fun μ => (S.iop P).leaf x W μ [] j) = unif _) ∧
    (S.iop P).PWI (S.Good P) := ⟨fun _ => rfl, S.leaf_unif P, S.pwi P⟩

/-- Good holds for some challenges -/
theorem protocol_good (h8 : 8 ≤ S.nr) (h : ∃ κ, ∃ r < 2 ^ 14, ∃ y < 2 ^ 14, P.mat κ r y ≠ 0) :
    ∃ cs : List S.Ch, cs.length = (S.iop P).n ∧ ∀ x ms, S.Good P x (ms, cs) := by
  obtain ⟨c, g⟩ := S.good_coins P h8 h
  exact ⟨_, by simp [Setup.iop], fun _ _ => (S.feed_range c _).good P g⟩

/-- Good cannot be dropped: two witnesses that differ off the zone are told apart on some challenges -/
theorem protocol_needs_good {x W W'} (h : S.Valid P x W) (h' : S.Valid P x W') {q p : ℕ} (hp : 256 ≤ p)
    (n : W q p ≠ W' q p) : ¬ (S.iop P).PWI fun _ _ => True := S.not_pwi P h h' hp n

variable [Fintype J]
omit [CharP F 2] [Finite K] [Finite F] [Fintype J] in
theorem protocol_leaves : Nat.card J = S.t * S.m := by simp [← Nat.card_congr S.strata]

/-- Theorem 3(b) for the protocol, for every shape: no hypothesis on h, H, Out or the shifts -/
theorem protocol_wi {V Z Pf : Type} [AddCommGroup V] [Finite V] [Finite Z]
    (C : Compiler _ S.Sent S.Ch J (Fin (S.nr + 3) → K) V Z Pf) (hG : C.Good = S.Good P)
    (hτ : Universal C.key) (hs : C.salt = unif V) (Adv : Adversary (Request (S.Valid P)) _) (Q : ℕ) :
    adv (game Adv (proveAll (S.iop P) C) Q false) (game Adv (proveAll (S.iop P) C) Q true)
      ≤ √(2 * Q * C.cap * (S.t * S.m) * (Nat.card Z / Nat.card V)) := by
  have := wi_game_bound (S.iop P) C (m := (Nat.card V : ℝ)⁻¹) (hG ▸ S.pwi P)
    ⟨hτ, fun s => by simp [hs], .inr ⟨fun _ => rfl, fun x W j _ => S.leaf_unif P x W j⟩⟩
    (cap_bounds_attempts _ C) (Nat.cast_nonneg _) Adv Q
  rwa [← Nat.card_eq_fintype_card, protocol_leaves S, ← div_eq_mul_inv, Nat.cast_mul] at this
end

section two
variable {F J N Pf : Type} [Field F] [Algebra Word F] [CharP F 2] [Finite F] [Fintype J]
  (S : Setup Word F J) (P : Constraints F)

/-- The prover of Appendix A at the two-slot shape: a public nonce from μ, a Hankel key, no shift,
salts of nine words, 256-bit digests, four attempts, all records shown.  The bound is 2^-149.5 √Q. -/
theorem two_slot_wi (hS : TwoSlot S.toShape) (μ : Law N) (h H Out : N → _)
    (Adv : Adversary (Request (S.Valid P)) _) (Q : ℕ) :
    let C : N → Compiler _ _ _ J _ Salt Digest Pf := fun ν =>
      ⟨S.Good P, h ν, H ν, Out ν, hankelKey 9 (.refl (Fin (S.nr + 3) → Word)), ret 0, unif _, 4⟩
    let att := fun x W => μ.bind fun ν =>
      ((C ν).key.bind fun T => attemptT (S.iop P) (C ν) T x W).map fun rc => (ν, rc)
    let g := game Adv (fun x W => retry (att x W) (fun o => (C o.1).result x o.2) 4) Q
    adv (g false) (g true) ≤ √(Q / 2 ^ 299) := by
  intro C att g
  obtain ⟨D, d⟩ := wi_nonce (S.iop P) (m := (Nat.card Salt : ℝ)⁻¹) μ C (fun _ => S.pwi P)
    (fun _ => ⟨hankelKey_universal _ _, fun s => (w_unif s).le,
      .inr ⟨fun _ => rfl, fun x W j _ => S.leaf_unif P x W j⟩⟩) 4
  refine (game_two Adv (by positivity) (fun x W r => (d x W r).2.dv) Q).trans ?_
  rw [← Nat.card_eq_fintype_card, protocol_leaves S, hS.2.2.2.1, hS.2.2.2.2.1, card_digest, card_words,
    ← div_eq_mul_inv]
  exact Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) Q])

/-- The same with salts from the tree generator of Section 7.  Challenges read the sealed tree
through its root, and only results are shown.  The bound is 2^-148.5 √Q. -/
theorem two_slot_tree (hS : TwoSlot S.toShape) (Y : Layout J) (μ : Law N) (node root h H' Out' : N → _)
    (Adv : Adversary (Request (S.Valid P)) (Option Pf)) (Q : ℕ) :
    let G := fun ν => Y.forest (node ν) (root ν)
    let C := fun ν => treeCompiler (Nd := Nodes J) (S.iop P) (G ν) (S.Good P) (h ν) (H' ν) (Out' ν)
      (hankelKey 9 (.refl (Fin (S.nr + 3) → Word))) (ret 0) (unif Salt) 4
    let att := fun x W => μ.bind fun ν =>
      ((C ν).key.bind fun T => attemptS (S.iop P) (C ν) (G ν).gen T x W).map ((C ν).result x)
    let g := game Adv (fun x W => first (att x W) 4) Q
    adv (g false) (g true) ≤ √(Q / 2 ^ 297) := by
  intro G C att g
  have hJ : Nat.card (Nodes J 0) = 56 * 2 ^ 12 := by
    rw [← hS.2.2.2.1, ← hS.2.2.2.2.1]; exact protocol_leaves S
  have t := fun ν => treeCompiler_onTree (Nd := Nodes J) (P := Pf) (S.iop P) (G ν) (t := 56)
    ⟨Nat.succ_pos _, fun _ => rfl⟩ (fun x m c => hS.2.2.2.1 ▸ S.few P x m c) (S.Good P) (h ν) (H' ν) (Out' ν)
    (hankelKey 9 (.refl _)) (ret 0) (unif Salt) 4
  choose D d using fun ν => attempt_law (J := Nodes J 0) (m := (Nat.card Salt : ℝ)⁻¹) (S.iop P) (C ν) (S.pwi P)
    ⟨hankelKey_universal _ _, fun s => (w_unif s).le, .inr ⟨fun _ => rfl, fun x W j _ => S.leaf_unif P x W j⟩⟩
  refine (tree_replace_game Adv (fun x W => μ.bind fun ν =>
      ((C ν).key.bind fun T => attemptT (J := Nodes J 0) (S.iop P) (C ν) T x W).map ((C ν).result x)) att
    (by positivity) (fun x W _ => ((DV.bindR μ fun ν _ =>
      forest_bound_attempt (t ν) (forest_ok Y _ _) rfl x W).mono (E_const _ _).le).kl) 4 Q).trans ?_
  rw [← twice]
  refine add_le_add ((game_two Adv (by positivity) (fun x W r => first_dv ((DV.bindR μ fun ν _ =>
    (d ν x W r).map ((C ν).result x)).mono (E_const _ _).le) 4) Q).trans ?_) ?_
  · rw [← Nat.card_eq_fintype_card, hJ, card_digest, card_words, ← div_eq_mul_inv]
    exact Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) Q])
  · rw [hJ, card_digest, card_words]
    exact Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) Q])

/-- Game UL with this protocol as the IOP, own pads, nonce, generator and hedging: 2^-148.5 √Q.
enc turns (x, ρ, y) into the eight public words, and hw says that the wires of advice that
satisfies Holds form a valid table, if its key and shift can be drawn. -/
theorem two_slot_ul (hS : TwoSlot S.toShape) (Y : Layout J) {X Dt CW D A' Sl Cl In T₀ T₁ : Type} {n n'' : ℕ}
    [AddCommGroup A'] [Finite A'] [AddGroup T₀] [AddGroup T₁] [Finite T₀] [Finite T₁]
    (c : Circuit F X Pf Dt CW D A' Salt Digest Sl Cl n n'') (enc wires)
    (hE : ∀ d, MultiAffine (c.E d))
    (hw : ∀ st a, c.Drawable a → c.Holds st a → S.Valid P (enc st) (wires st a))
    (hτ : c.PadDraws) (μ : Law N) (node root h H' Out' : N → _)
    (F₁ : In × T₁ → T₀) (F₂ : In × T₀ → T₁) (a : In → T₁ → Option _) (inp : X → _ → ℕ → In) :
    let I := (S.iop P).comap enc
    let G := fun ν => Y.forest (node ν) (root ν)
    let C := fun ν => treeCompiler (Nd := Nodes J) I (G ν) (fun st => S.Good P (enc st)) (h ν) (H' ν) (Out' ν)
      (hankelKey 9 (.refl (Fin (S.nr + 3) → Word))) (ret 0) (unif Salt) 1
    (∀ x u i, c.Valid x u → (unif T₁).map (a (inp x u i))
      = μ.bind fun ν => c.deriveS (J := Nodes J 0) I (C ν) wires (G ν).gen x u) →
    ∀ (Adv : Adversary (Request c.Valid) _) (Q : ℕ),
      let g := game Adv (fun x u => hedged F₁ F₂ a (inp x u) 4) Q
      adv (g false) (g true) ≤ √(Q / 2 ^ 297) := by
  intro I G C ha Adv Q
  exact ul_at_sizes Y c (by rw [← hS.2.2.2.1, ← hS.2.2.2.2.1]; exact protocol_leaves S) I wires μ C node root hE hw hτ
    (fun _ st => S.pwi P (enc st)) (fun _ => rfl)
    (fun _ => ⟨hankelKey_universal _ _, fun s => (w_unif s).le,
      .inr ⟨fun _ => rfl, fun st W j _ => S.leaf_unif P (enc st) W j⟩⟩)
    (fun _ => treeCompiler_onTree (Nd := Nodes J) I _ ⟨Nat.succ_pos _, fun _ => rfl⟩
      (fun st m c => hS.2.2.2.1 ▸ S.few P (enc st) m c) _ _ _ _ _ _ _ _) F₁ F₂ a inp ha Adv Q

/-- some additive map is not a Hankel key -/
theorem not_hankel {A : Type} [AddCommGroup A] (φ : (Fin 3 → Word) ≃+ A) :
    ∃ T : Salt →+ A, (hankelKey 9 φ).w T = 0 := by
  refine ⟨φ.toAddMonoidHom.comp ((AddMonoidHom.single (fun _ => Word) 1).comp
    (Pi.evalAddMonoidHom (fun _ => Word) 0)), by_contra fun h => ?_⟩
  obtain ⟨θ, -, e⟩ := supp_map h
  have a := congrFun (φ.injective (DFunLike.congr_fun e (Pi.single 0 1))) 1
  have b := congrFun (φ.injective (DFunLike.congr_fun e (Pi.single 1 1))) 0
  simp [hankel] at a b
  exact one_ne_zero (a.symm.trans b)

attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret in
/-- The hypotheses of two_slot_ul hold together, for the one-slot circuit and tables tb that read the
pad's key and the private input.  The tables are assumed valid only at Hankel keys, although Holds is
also met at another key.  The draws are the nonce, the pad's draws, the key, the masks and the generator's seed. -/
theorem two_slot_ul_instance (hS : TwoSlot S.toShape) (Y : Layout J) (x₀) (tb : _ → F × F → _)
    (v : ∀ T w, (hankelKey 9 (S.tri.symm.trans (AddEquiv.funUnique (Fin 1) F).symm)).w T ≠ 0 →
      S.Valid P x₀ (tb T w)) (π : Pf) (h' : _ → Digest) (Gc) (node root h H' Out' : (Fin 4 → Word) → _) :
    let c := oneSlot Pf h' Gc (hankelKey 9 (S.tri.symm.trans (AddEquiv.funUnique (Fin 1) F).symm))
    let I := (S.iop P).comap fun _ => x₀
    let G := fun ν => Y.forest (node ν) (root ν)
    let C := fun ν => treeCompiler (Nd := Nodes J) I (G ν) (fun _ => S.Good P x₀) (h ν) (H' ν) (Out' ν)
      (hankelKey 9 (.refl (Fin (S.nr + 3) → Word))) (ret 0) (unif Salt) 1
    c.Valid 1 (fun _ => (false, 0, π, 0, 0), (1, 1)) ∧ c.Valid 1 (fun _ => (true, 1, π, 1, 1), 0) ∧
    (∃ st a, c.Holds st a ∧ c.key.w a.T = 0) ∧
    ∃ a : (F × _) × ℕ → (Fin 4 → Word) × ((Fin (3 + 9 - 1) → Word) × (Fin 1 → F) × Unit × Salt) ×
        (Fin (S.nr + 3 + 9 - 1) → Word) × S.Mask × Unit × (Fin 23878 → Word) → Option _,
      (∀ x u i, (unif _).map (a ((x, u), i)) = (unif _).bind fun ν =>
        c.deriveS (J := Nodes J 0) I (C ν) (fun _ a => tb a.T a.w) (G ν).gen x u) ∧
      ∀ (F₁ : _ → Fin 4 → Word) F₂ Adv (Q : ℕ),
        let g := game (R := c.Valid) Adv (fun x u => hedged F₁ F₂ a (fun i => ((x, u), i)) 4) Q
        adv (g false) (g true) ≤ √(Q / 2 ^ 297) := by
  intro c I G C
  have s : Drawn Unit (pi fun _ : Fin I.n => ret (0 : Fin (S.nr + 3) → Word)) := by
    rw [pi_ret]; exact Drawn.ret _
  have k : ∀ {A : Type} [AddCommGroup A] {a} (φ : (Fin a → Word) ≃+ A),
      Drawn (Fin (a + 9 - 1) → Word) (hankelKey 9 φ) := fun _ => Drawn.unif.map _
  have z : Drawn Unit (ret (0 : Fin 1 → F)) := Drawn.ret _
  have m : ∀ st w, Drawn S.Mask (I.coins st w) := fun _ _ => Drawn.unif
  choose a ha using fun q : (F × _) × ℕ => Drawn.unif.bind fun ν : Fin 4 → Word =>
    drawn_deriveS (J := Nodes J 0) c I (C ν) (fun _ a => tb a.T a.w) (G ν).gen q.1.1 q.1.2 (k _) z (k _) m s
      (forest_seed Y _ _)
  have u : c.Valid 1 (fun _ => (true, 1, π, 1, 1), 0) :=
    ⟨fun _ => (oneSlot_check _ _ _ _).mpr (by simp), .inr rfl⟩
  obtain ⟨T, hT⟩ := not_hankel (S.tri.symm.trans (AddEquiv.funUnique (Fin 1) F).symm)
  exact ⟨⟨fun _ => (oneSlot_check _ _ _ _).mpr (by simp), .inl (by simp)⟩, u,
    ⟨_, _, c.acc_holds (oneSlot_degree _ _ _) u 0 0 0 T, hT⟩, a, fun _ _ _ => ha _,
    fun F₁ F₂ Adv Q => two_slot_ul S P hS Y c (fun _ => x₀) (fun _ a => tb a.T a.w) (oneSlot_degree _ _ _)
      (fun _ _ d _ => v _ _ d.1)
      (oneSlot_pad _ _ _ (hankelKey_universal _ _)) _ node root h H' Out' F₁ F₂ a _ (fun _ _ _ _ => ha _) Adv Q⟩
end two

/-- The two-slot shape exists over GF(2^64) and GF(2^192), with X a root of X⁶⁴ + X⁴ + X³ + X + 1
and the prototype's powers of α.  The small circuit has a statement with two witnesses and a table that is not one, and good challenges. -/
theorem two_slot_exists : ∃ S : Setup Word Chal (Fin 56 × Fin (2 ^ 12)), TwoSlot S.toShape ∧
    PrototypePowers S.toShape ∧ S.pmax = 15360 ∧ S.x ^ 64 + S.x ^ 4 + S.x ^ 3 + S.x + 1 = 0 ∧
    Nonempty (Layout (Fin 56 × Fin (2 ^ 12))) ∧
    (∃ x W W' W'', S.Valid (toy Chal) x W ∧ S.Valid (toy Chal) x W' ∧ W 3 256 ≠ W' 3 256 ∧
      ¬ S.Valid (toy Chal) x W'') ∧
    ∃ cs : List S.Ch, cs.length = (S.iop (toy Chal)).n ∧ ∀ x ms, S.Good (toy Chal) x (ms, cs) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Pad 12 6 2) (β := Fin 159)
    (by rw [(protocol_pads 0 0 0).2.2]; simp)
  obtain ⟨S, hS, hx⟩ : ∃ S : Setup Word Chal (Fin 56 × Fin (2 ^ 12)), S.toShape = _ ∧ _ :=
    setup_of_shape ⟨12, 6, 51, 2, 56, 2 ^ 12, 15360, 0, (· == 2), fun j => (j / 4, 256 + j % 4),
      ⟨fun κ => 97 + e κ, fun a b h => e.injective (Fin.ext (Nat.add_left_cancel h))⟩,
      fun l => if l = 0 then 1 else 3 * l, fun l => if l = 0 then 2 else 3 * l + 1,
      fun l => if l = 1 then 5 else 9, 8,
      by norm_num, by norm_num, by norm_num, by norm_num, fun j => by omega,
      fun κ => by have := (e κ).2; exact ⟨Nat.le_add_right .., show 97 + _ < _ by omega⟩, rfl, rfl⟩ (by norm_num)
  have t : TwoSlot S.toShape := hS ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have pw : PrototypePowers S.toShape := hS ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have pm : S.pmax = 15360 := congrArg Shape.pmax hS
  have pb : S.pub = fun j => (j.1 / 4, 256 + j.1 % 4) := congrArg Shape.pub hS
  clear hS
  let tb := fun (a b : Word) q p => if q = 0 ∧ p = 256 then 1 else if q = 3 ∧ p = 256 then a
    else if q = 3 ∧ p = 257 then b else 0
  have v : ∀ a b, S.Valid (toy Chal) (Pi.single 0 1) (tb a b) ↔ a * b = 0 := fun a b => by
    obtain ⟨t1, t2, t3, -, -, t4, t5, t6⟩ := t
    rw [toy_valid S ⟨t1, t2, by omega, t4, t5, t6, by omega⟩ _ _ fun q p h => by
      simp only [tb]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)], pb]
    refine ⟨fun h => by simpa [tb] using h.2.2.2.1, fun h => ⟨rfl, fun j => ?_, by simp [tb], by simpa [tb] using h,
      by simp [tb], by simp [tb]⟩⟩
    fin_cases j <;> simp [tb]
  exact ⟨S, t, pw, pm, hx, layout_exists _ (by simp),
    ⟨_, tb 0 0, tb 1 0, tb 1 1, (v _ _).mpr (by simp), (v _ _).mpr (by simp), by simp [tb],
      fun h => by simpa using (v _ _).mp h⟩,
    protocol_good S _ (by rw [t.2.2.1]; norm_num) ⟨0, 0, by simp, 8, by simp, by simp [toy]⟩⟩

#print axioms protocol_pads
#print axioms protocol_claim
#print axioms weights_public
#print axioms protocol_supports
#print axioms protocol_complete
#print axioms protocol_hides
#print axioms protocol_good
#print axioms protocol_needs_good
#print axioms protocol_wi
#print axioms two_slot_wi
#print axioms two_slot_tree
#print axioms two_slot_ul
#print axioms two_slot_ul_instance
#print axioms two_slot_exists
end ReproofResults
end Reproofs
