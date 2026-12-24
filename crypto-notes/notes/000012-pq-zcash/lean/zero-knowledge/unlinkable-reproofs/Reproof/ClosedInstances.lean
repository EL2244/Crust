import Reproof.RecursiveStatements
import Reproof.GameAttacks
/-! Closed instances: the hypotheses of the recursive theorems, of Theorem 10, of Theorem 6 on a
compiler, of Theorem 8(b) on a circuit and of Theorem 5 hold together on fixed data. -/
open Finset Classical Module
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 1000
noncomputable section
namespace Reproofs
open Law

section
variable (F : Type) [Field F] (U Y : Type) [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

/-- a toy hash, not collision resistant: output j is (1 + ∑ (j + 1)^i u_i)^5 -/
def quintic (u : U) : Y :=
  (coord F Y).symm fun j => (1 + ∑ i : Fin _, ((j : ℕ) + 1 : F) ^ (i : ℕ) * coord F U u i) ^ 5

theorem quintic_program : ∃ p : Prog F U Y, p.Within 74 ∧ p.Within 75 ∧ p.eval = quintic F U Y := by
  obtain ⟨p, a, b⟩ := (Comp.pi (f := fun (u : U) (j : Fin (finrank F Y)) => _) fun j =>
    (Comp.pow 3 5 (by norm_num)).on
      (f := fun u => 1 + ∑ i : Fin _, ((j : ℕ) + 1 : F) ^ (i : ℕ) * coord F U u i) (by fun_prop)).post
    (g := fun v => (coord F Y).symm v.2) (by fun_prop)
  rw [Fintype.card_fin] at a
  exact ⟨p, by unfold Prog.Within; omega, by unfold Prog.Within; omega, b⟩

variable {F U} in
theorem Gates.length_toList : ∀ {k : ℕ} (gs : Gates F U k), gs.toList.length = k
  | _, nil => rfl
  | _, snoc gs _ _ => congrArg (· + 1) gs.length_toList
end

/-- every leaf holds the bit b in each word, plus a public shift, under a public key -/
def ShownLeak.bitLeaves (J V : Type) [AddCommGroup V] :
    ShownLeak.Shown ((V →+ Fin 54 → Word) × (Fin 54 → Word)) J (Fin 54 → Word) V where
  T o _ := o.1
  u o b _ := (if b then 1 else 0) + o.2
  ne o _ h := by simpa using congrFun h 0

namespace ReproofResults
local notation "𝕂" => ZMod bigPrime

/-- The recursive circuit at the large sizes, with toy hashes and a Φ that adds, where a fresh
statement is the product of two private values.  The hypotheses of Theorem 10 hold for it. -/
theorem recursive_instance : ∃ (P : Par 𝕂) (H : Hashes P) (B : Build H),
    P.OK ∧ P.Large ∧ 2 ^ 192 ≤ Nat.card 𝕂 ∧ P.nx = 1 ∧ P.nw = 2 ∧ P.r = 4 ∧
    H.Budget 75 ∧ H.Fits ∧ H.Adds (fun w _ => ∏ i, w i) ∧
    (H.leaf.eval = quintic 𝕂 _ _ ∧ H.first.eval = quintic 𝕂 _ _ ∧ H.pad.eval = quintic 𝕂 _ _ ∧
      H.seed.eval = quintic 𝕂 _ _ ∧ (∀ i, (H.G i).eval = quintic 𝕂 _ _) ∧
      ∀ u j, quintic 𝕂 _ (Fin P.t → 𝕂) u j ≠ 0 →
        H.query.eval u j = quintic 𝕂 _ (Fin P.t → 𝕂) u j ^ (3 * 2 ^ 177)) ∧
    B.sys.Compiles B.pos (P.inst B.M) ∧
    (∃ (b : B.circuit.LastBlock) (g : Gate 𝕂), g ∈ b.gs ∧ b = B.last ∧
      B.iop.R = B.circuit.Rstar b ∧ B.circuit.PadDraws ∧ B.iop.PWI (H.compiler B.M).Good ∧
      Draws B.iop (H.compiler B.M) (Nat.card P.V : ℝ)⁻¹ ∧
      AttemptsLe B.iop (B.circuit.checked (H.compiler B.M)) (1 : ℕ)) ∧
    (∀ x w, B.circuit.Valid x (input x ![null B, null B] w) ↔ x = fun _ => ∏ i, w i) ∧
    (∃ x u₀ u₁, B.circuit.Valid x u₀ ∧ B.circuit.Valid x u₁ ∧
      (u₀.1 0).1 = false ∧ (u₁.1 0).1 = true) ∧
    ∀ (Adv : Adversary (Request B.circuit.Valid) _) (Q : ℕ), Q ≤ 2 ^ 64 →
      adv (game Adv (der B) Q false) (game Adv (der B) Q true) ≤ 1 / 2 ^ 128 := by
  obtain ⟨P, ok, lg, c, -, e1, e2, e3, bd, h⟩ := recursive_closed 1 2 (by norm_num) (by norm_num)
  obtain ⟨f, f1, f2⟩ := (Comp.prodFin (F := 𝕂) P.nw).post
    (g := fun v (_ : Fin P.nx) => v.2) (by fun_prop)
  obtain ⟨a1, -, b1, c1⟩ := quintic_program 𝕂 (𝕂 × P.A × P.V) P.Z
  obtain ⟨a2, -, b2, c2⟩ := quintic_program 𝕂
    (P.St × (Fin P.e → P.A) × (P.L → P.Z)) ((Fin 2 × Fin P.κ → 𝕂) × 𝕂)
  obtain ⟨a3, -, b3, c3⟩ := quintic_program 𝕂 (P.Pt × P.V') P.Z
  obtain ⟨a4, -, b4, c4⟩ := quintic_program 𝕂 P.Seed (Fin P.r → 𝕂)
  obtain ⟨a5, -, b5, c5⟩ := quintic_program 𝕂
    ((Fin P.r → 𝕂) × (Fin P.n → 𝕂 × 𝕂)) 𝕂
  obtain ⟨g, b6, -, c6⟩ := quintic_program 𝕂
    ((P.St × (Fin P.e → P.A) × (P.L → P.Z)) × P.Psi) (Fin P.t → 𝕂)
  obtain ⟨H, bu, ad, rfl, rfl, rfl, rfl, e, q⟩ :=
    h a1 a2 a3 a4 (fun _ => a5) g f b1 b2 b3 b4 (fun _ _ => b5) b6 (by omega)
  obtain ⟨B⟩ := bd H bu
  rw [f2] at ad
  rw [c6] at q
  obtain ⟨g₀, hg⟩ := List.exists_mem_of_length_pos (l := B.last.gs)
    (B.acc.length_toList.symm ▸ B.wU.pos)
  obtain ⟨v, π, ρ, y, -, v'⟩ := recursive_two_inputs B ad 0
  refine ⟨P, H, B, ok, lg, c, e1, e2, e3, bu, recursive_large_fits lg bu, ad,
    ⟨c1, c2, c3, c4, fun i => by rw [e]; exact c5, q⟩, B.compiles,
    ⟨_, g₀, hg, rfl, rfl, ⟨keyOf_universal, .inl rfl⟩, B.iop_pwi, B.draws, attemptsLe_cap _ _⟩,
    fun x w => ?_, ⟨_, _, _, v, v', rfl, rfl⟩, (recursive_large B lg c).1⟩
  obtain ⟨n, -, -, v⟩ := recursive_complete B
  simp only [v, ad _, Fin.forall_fin_two]
  exact (and_iff_right ⟨n, n⟩).trans (by simp [null, Par.bit])

/-- a program for x = u₀ u₁ compiles, and its matrix has a witness with advice u exactly then -/
theorem program_instance (F : Type) [Field F] :
    ∃ (p : Prog F ((Fin 1 → F) × F × F) F) (S : Inst F (Sys.Slot F _ (Fin p.k))),
      p.sys.Compiles (fun s => (s, 0)) S ∧ S.I.Nonempty ∧ Disjoint S.I S.L ∧ ∀ (x : Fin 1 → F) u,
        (∃ w, S.Rel (xhat x S.nM) w ∧ (Sys.wires (fun s => (s, 0)) w).1.2 = u) ↔ x 0 = u.1 * u.2 := by
  obtain ⟨p, -, e⟩ := (Comp.mul₀ (F := F) (f := fun v : (Fin 1 → F) × F × F => v.2.1)
    (g := fun v => v.2.2) (by fun_prop) (by fun_prop)).post (g := fun v => v.1.1 0 - v.2) (by fun_prop)
  have h : p.sys.Compiles (fun s => (s, 0)) ⟨{0}, {1}, 1, _, p.sys.matrix (fun s => (s, 0)) _⟩ :=
    ⟨fun _ _ h => congrArg Prod.fst h, fun _ => mem_singleton_self _, le_rfl, rfl⟩
  exact ⟨p, _, h, singleton_nonempty _, by simp, fun x u => by
    rw [program_faithful p h, e, sub_eq_zero]⟩

/-- The hypotheses of tree_at_sizes hold together, for the IOP of Section 6 with 56 queries, a
relation a * b = 0 and any hashes. -/
theorem tree_instance (P : Type) : ∃ (S : Inst Word (Fin 26)) (Y : Layout S.L)
    (φ : (Fin 54 → Word) ≃+ Inst.Col Word (Fin 26)), S.t = 56 ∧ Nat.card S.L = 56 * 2 ^ 12 ∧
    (∀ a b, S.Rel 0 (fun p _ => if p.1 = 0 then a else b) ↔ a * b = 0) ∧ ∀ node root h H' Out',
    let G := Y.forest node root
    let K := treeCompiler (Nd := Nodes S.L) (P := P) S.iop G (fun _ _ => True) h H' Out'
      (hankelKey 9 φ) (ret 0) (unif Salt) 4
    OnTree (Nd := Nodes S.L) S.iop K G 56 ∧ G.OK 56 ∧ S.iop.PWI K.Good ∧ K.cap = 4 ∧
      K.salt = unif Salt ∧ Draws S.iop K (Nat.card Salt : ℝ)⁻¹ := by
  obtain ⟨S, i, hL, ht, hN, ⟨φ⟩, ⟨Y⟩, r⟩ := ligero_sizes_exist
  have hI : S.I.Nonempty := i ▸ singleton_nonempty _
  refine ⟨S, Y, φ, ht, by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hN], r,
    fun node root h H' Out' => ⟨treeCompiler_onTree (Nd := Nodes S.L) S.iop _
      ⟨Nat.succ_pos 2, fun _ => rfl⟩ (fun x m c => ?_) _ _ _ _ _ _ _ _, forest_ok Y _ _, S.pwi hI hL,
      rfl, rfl, hankelKey_universal _ _, fun s => (w_unif s).le,
      Or.inr ⟨fun _ => rfl, fun _ w ζ _ => S.leaf_unif hI hL (by omega) w ζ⟩⟩⟩
  cases c with
  | nil => rw [filter_false_of_mem (by rintro _ _ ⟨_, _, e, -⟩; cases e)]; simp
  | cons c₂ c =>
    refine (card_le_card (t := univ.image c₂.2) fun ζ hζ => ?_).trans
      (card_image_le.trans (by simp [ht]))
    obtain ⟨_, _, e, q, rfl⟩ := (mem_filter.mp hζ).2
    obtain ⟨rfl, -⟩ := List.cons.inj e
    exact mem_image_of_mem _ (mem_univ q)

attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret in
/-- The hypotheses of circuit_wi_cloned hold together, for the one-slot circuit of example_ul_sizes,
random F₁ and F₂, and tapes from the adversary.  Requests with distinct numbers obey the rule. -/
theorem cloned_instance {J P : Type} [Fintype J] [Finite P] (hJ : Nat.card J = 56 * 2 ^ 12)
    (Y : Layout J) (π : P) (h' : _ → Digest) (G enc) (node root : (Fin 4 → Word) → _)
    (h H' Out' : (Fin 4 → Word) → _) (Q : ℕ) :
    let c := oneSlot P h' G (hankelKey 9 (AddEquiv.refl (Fin 1 → Word)))
    let I := sealAll Word (Nodes J 0) c.Holds enc
    let K := fun ν => treeCompiler I (Y.forest (node ν) (root ν)) (fun _ _ => True) (h ν) (H' ν)
      (Out' ν) (hankelKey 9 (AddEquiv.refl (Fin 54 → Word))) (unif _) (unif Salt) 1
    let pr := fun b (q : Request c.Valid × (Fin Q × Fin 4) × (Fin 4 → Word) × (Fin 24017 → Word)) =>
      (((q.1.1.1, q.1.1.2 b), q.2.1), q.2.2)
    c.Valid 1 (fun _ => (false, 0, π, 0, 0), (1, 1)) ∧ c.Valid 1 (fun _ => (true, 1, π, 1, 1), 0) ∧
    (∀ l : List _, (l.map fun q => q.2.1).Nodup → TapeRule pr (fun i => i.2.2) Q l) ∧
    ∃ a : (Word × _) × Fin Q × Fin 4 → (Fin 24017 → Word) → Option _,
      (∀ i, (unif _).map (a i) = (unif _).bind fun ν =>
        c.deriveS I (K ν) (fun _ a => a) (Y.forest (node ν) (root ν)).gen i.1.1 i.1.2) ∧
      ∀ Adv : Adversary _ _, (∀ hist q, (Adv.ask hist).w (some q) ≠ 0 →
          TapeRule pr (fun i => i.2.2) Q (q :: hist.map Prod.fst)) →
        let g := saltedGame Adv pr a (Q * 4)
        adv ((unif _).bind (g false)) ((unif _).bind (g true))
          ≤ √(Q / 2 ^ 297) + 4 * Q ^ 2 / 2 ^ 256 := by
  intro c I K pr
  obtain ⟨v, v', a, ha, -⟩ := example_ul_sizes hJ Y π h' G enc node root h H' Out'
  refine ⟨v, v', fun l n => ?_, fun i => a (i.1, 0), fun i => ha _ _ _, fun Adv hA => ?_⟩
  · have j := List.inj_on_of_nodup_map n
    have e : ∀ b, ∀ q ∈ l, ∀ q' ∈ l, pr b q = pr b q' → q = q' := fun b q hq q' hq' e =>
      j hq hq' (congrArg (·.1.2) e)
    refine ⟨fun q hq q' hq' => ⟨fun x => e _ q hq q' hq' x ▸ rfl, fun x => e _ q hq q' hq' x ▸ rfl⟩,
      fun b i => ?_⟩
    have := (((List.Nodup.of_map _ n).filter fun q => decide ((pr b q).1.2.2 = i)).map_on
      (f := fun q => q.2.1.1) fun x hx y hy r => by
        simp only [List.mem_filter, decide_eq_true_eq] at hx hy
        exact j hx.1 hy.1 (Prod.ext r (hx.2.trans hy.2.symm))).length_le_card
    simpa using this
  · intro g
    refine (circuit_wi_cloned c I (fun _ a => a) (unif _) K _ 56 (oneSlot_degree _ _ _) (fun _ _ _ h => h)
      (oneSlot_pad _ _ _ (hankelKey_universal _ _)) (fun _ => sealAll_pwi _ _ _) (fun _ => rfl)
      (fun _ => ⟨hankelKey_universal _ _, fun s => (w_unif s).le, Or.inl rfl⟩)
      (fun _ => treeCompiler_onTree _ _ ⟨Nat.one_pos, fun _ => rfl⟩ (fun _ _ _ => by simp [I, sealAll])
        _ _ _ _ _ _ _ _) (fun _ => forest_ok Y _ _) (fun i => a (i.1, 0)) Prod.fst pr _
      (fun b q => ha q.1.1.1 (q.1.1.2 b) 0) Adv Q hA (unif _) (fun k => k) (prf := 0)
      fun _ => (abs_eq_zero.mpr (sub_self _)).le).trans ?_
    rw [show Nat.card (Nodes J 0) = _ from hJ, card_digest, card_words, card_words, card_words,
      ← twice, mul_zero, add_zero, add_right_comm]
    refine add_le_add (add_le_add ?_ ?_) (le_of_eq (by norm_num)) <;>
      exact Real.sqrt_le_sqrt (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) Q])

/-- Theorem 5(a) on 56 · 2^12 shown leaves, with 256-bit digests, 576-bit salts and any draws -/
theorem shown_instance (μ : Bool → Law _) :
    let S := ShownLeak.bitLeaves (Fin (56 * 2 ^ 12)) Salt
    √(56 * 2 ^ 12 / 2 ^ 320) / 4 ≤ SD (S.world Digest (μ false) false) (S.world Digest (μ true) true) := by
  have := Fintype.ofFinite Salt
  have c : Fintype.card Salt = 2 ^ 576 := by rw [← Nat.card_eq_fintype_card, card_words]
  refine le_trans (le_of_eq ?_) (shown_leak_hashes Digest _ μ (by rw [card_digest]; norm_num)
    (by rw [c, card_digest, Fintype.card_fin]; norm_num))
  rw [c, card_digest, Fintype.card_fin]; congr 2; norm_num

/-- Theorem 5(b) with 128-bit salts and any draws, and 5(c) with one 576-bit salt for all leaves:
on 56 shown leaves with 256-bit digests both bounds are at least 1/2. -/
theorem shown_short_instance :
    (∀ μ : Bool → Law _, let S := ShownLeak.bitLeaves (Fin 56) (Fin 2 → Word)
      1 / 2 ≤ SD (S.world Digest (μ false) false) (S.world Digest (μ true) true)) ∧
    ∀ o, let S := ShownLeak.bitLeaves (Fin 56) Salt
      let μ := (unif Salt).map fun s => (o, fun _ => s)
      1 / 2 ≤ SD (S.world Digest μ false) (S.world Digest μ true) := by
  have c : ∀ n [Fintype (Fin n → Word)], Fintype.card (Fin n → Word) = 2 ^ (64 * n) := fun n _ => by
    rw [← Nat.card_eq_fintype_card, card_words]
  have := Fintype.ofFinite (Fin 2 → Word)
  have := Fintype.ofFinite Salt
  refine ⟨fun μ => le_trans ?_ (shown_leak_collision Digest _ μ),
    fun o => le_trans ?_ (shown_leak_support_form Digest _ fun _ => _)⟩
  · rw [c, card_digest, Fintype.card_fin]
    have a := one_add_mul_le_pow (a := -((2 ^ 256 : ℕ) : ℝ)⁻¹) (by norm_num) (2 ^ (64 * 2))
    have b : (1 - ((2 ^ 256 : ℕ) : ℝ)⁻¹) ^ 2 ^ (64 * 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [← sub_eq_add_neg] at a
    generalize (1 - ((2 ^ 256 : ℕ) : ℝ)⁻¹) ^ 2 ^ (64 * 2) = y at a b ⊢
    norm_num at a
    linarith [pow_le_of_le_one (a := 1 - y) (n := 56) (by linarith) (by linarith) (by norm_num)]
  · have a : (((unif Salt).map fun s => (o, fun _ : Fin 56 => s)).w.support.card : ℝ) ≤ 2 ^ (64 * 9) := by
      exact_mod_cast (card_le_card (t := univ.image fun s => (o, fun _ => s)) fun x hx => by
        obtain ⟨s, -, e⟩ := supp_map (Finsupp.mem_support_iff.mp hx)
        exact mem_image.mpr ⟨s, mem_univ _, e⟩).trans (card_image_le.trans (c 9).le)
    have b : ((2 ^ 256 : ℕ) : ℝ)⁻¹ ^ 56 ≤ ((2 ^ 256 : ℕ) : ℝ)⁻¹ ^ 3 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num)
    rw [card_digest, Fintype.card_fin]
    linarith [mul_le_mul a b (by positivity) (by positivity),
      show (2 : ℝ) ^ (64 * 9) * ((2 ^ 256 : ℕ) : ℝ)⁻¹ ^ 3 ≤ 1 / 2 by norm_num]
end ReproofResults
end Reproofs

#print axioms Reproofs.ReproofResults.recursive_instance
#print axioms Reproofs.ReproofResults.program_instance
#print axioms Reproofs.ReproofResults.tree_instance
#print axioms Reproofs.ReproofResults.cloned_instance
#print axioms Reproofs.ReproofResults.shown_instance
#print axioms Reproofs.ReproofResults.shown_short_instance
