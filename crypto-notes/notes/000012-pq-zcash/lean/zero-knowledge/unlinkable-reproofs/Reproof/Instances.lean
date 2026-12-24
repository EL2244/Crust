import Reproof.Parameters
/-! Instances at the sizes of Section 7, and closed instances of Theorems 10 and 12. -/
open Finset Classical
set_option exponentiation.threshold 1000
noncomputable section
namespace Reproofs
open Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret

/-- The compiler on a forest: H' reads the root, and Out' the root, the opened salts and the
digests of the side nodes. -/
def treeCompiler {X W Ω Msg C A P B L V Z : Type} {Nd : ℕ → Type} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup L] [Fintype (Nd 0)] [Inhabited Z] (I : IOP X W Ω Msg C (Nd 0) A)
    (G : Forest Nd B L V Z) (Good : X → View Msg C → Prop) (h : X → Nd 0 → A × V → Z)
    (H' : X → (V →+ A) → List A → List Msg → Z → C)
    (Out' : X → (V →+ A) → List A → View Msg C → Z → (Nd 0 → Option V) → (∀ i, Nd i → Option Z) → Option P)
    (key : Law (V →+ A)) (shift : Law A) (salt : Law V) (cap : ℕ) :
    Compiler X Msg C (Nd 0) A V Z P :=
  let up := fun (d : Nd 0 → Option Z) => G.up fun j => (d j).getD default
  { Good, h, key, shift, salt, cap
    H := fun x T k m d _ => H' x T k m (G.root (up d G.i₀))
    Out := fun x rc => rc.2.2.2.bind fun o => Out' x rc.1 rc.2.1 o.1 (G.root (up rc.2.2.1 G.i₀)) o.2
      fun i n => if G.Side (univ.filter (I.opened x o.1.1 o.1.2.tail)) i n
        then some (up rc.2.2.1 i n) else none }

/-- an IOP that seals enc w in every leaf and opens none -/
def sealAll {X W A : Type} (C J : Type) [Zero A] (R : X → W → Prop) (enc : W → A) :
    IOP X W Unit Unit C J A :=
  ⟨R, 1, fun _ => 0, fun _ _ => ret (), fun _ _ _ _ => (), fun _ w _ _ _ => enc w,
    fun _ _ _ _ => False, fun _ _ _ _ => 0, fun _ _ _ _ _ _ _ h => h.elim⟩

section circuit
variable {F X P Dt CW D A' V' Z' Sl Cl : Type} [Field F] [AddCommGroup A'] [AddCommGroup V']
  {n n'' : ℕ}

/-- a last block with no gates, whose inputs are the values that its assertions read -/
def Circuit.plainBlock (c : Circuit F X P Dt CW D A' V' Z' Sl Cl n n'')
    (hE : ∀ d, MultiAffine (c.E d)) : c.LastBlock where
  inp st a := let G := c.G st.1 a.ch a.T a.k (c.h' (c.h₀ a.η + a.k + a.T a.s, a.s))
    c.U a.ch (G []) st.2.1 :: gamEnd st.2.1 a.ms (c.Γ₀ a.ch (G [])) :: List.ofFn fun i => G (sofar a.ms i)
  gs := []
  wG i := i + 2
  wU := 0
  wΓ := 1
  computes st a := ⟨fun i => by simp [wiresOf], rfl, rfl⟩
  degree := hE

/-- One slot, the table with extension ρ ↦ ρ 0, and one claim: the child's own (ρ, y).
A statement x is a product of two private values, or a copy of the child's. -/
def oneSlot (P : Type) {V' Z' : Type} [AddCommGroup V'] (h' : (Fin 1 → F) × V' → Z')
    (G : F → (Unit → Trip F F P 1 × F × F) → (V' →+ Fin 1 → F) → (Fin 1 → F) → Z' → List (F × F) → F)
    (τ : Law (V' →+ Fin 1 → F)) :
    Circuit F F P (F × F) (F × F) F (Fin 1 → F) V' Z' Unit Unit 1 1 where
  μ z := if z 0 then 1 else 0
  E d ρ := d * ρ 0 + (1 - d) * (1 - ρ 0)
  child t := if t.1 then (t.2.2.2.1 0, t.2.2.2.2) else (0, 0)
  rows t w := w = if t.1 then (t.2.2.2.1 0, t.2.2.2.2) else (0, 0)
  claim w _ := w
  Φ x ch w := w.1 * w.2 = x ∨ ch () = (true, x)
  idx _ := ((), ())
  h₀ := id
  h' := h'
  G := G
  key := τ
  shift := ret 0
end circuit

theorem sum_cube_one {F : Type} [Field F] (f : (Fin 1 → Bool) → F) :
    ∑ z, f z = f (fun _ => true) + f fun _ => false := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]; rfl

theorem drawn_deriveS {F X P Dt CW D A' V' Z' Sl Cl : Type} [Field F] [AddCommGroup A']
    [AddCommGroup V'] {n n'' : ℕ} (c : Circuit F X P Dt CW D A' V' Z' Sl Cl n n'') [Finite F] [Finite V']
    {W Ω Msg C J A V Z : Type} [AddCommGroup A] [AddCommGroup V]
    (I : IOP (X × (Fin n → F) × F) W Ω Msg C J A) (K : Compiler _ Msg C J A V Z P) (wires σ x u)
    {a b d e f g : Type} [Finite a] [Nonempty a] [Finite b] [Nonempty b] [Finite d] [Nonempty d]
    [Finite e] [Nonempty e] [Finite f] [Nonempty f] [Finite g] [Nonempty g]
    (ha : Drawn a c.key) (hb : Drawn b c.shift) (hd : Drawn d K.key)
    (he : ∀ st w, Drawn e (I.coins st w)) (hf : Drawn f (pi fun _ : Fin I.n => K.shift))
    (hg : Drawn g σ) :
    Drawn ((a × (Fin n → F) × b × V') × d × e × f × g) (c.deriveS I K wires σ x u) := by
  have m : ∀ {α β : Type} (μ : Law α) (k : α → β), (μ.bind fun t => ret (k t)) = μ.map k :=
    fun _ _ => ext_E fun _ => by simp
  simp only [Circuit.deriveS, Circuit.accLaw, attemptS, bind_eq, pure_eq, m]
  exact (ha.bind fun _ => Drawn.unif.bind fun _ => hb.bind fun _ => Drawn.unif.map _).bind fun _ =>
    hd.bind fun _ => ((he _ _).bind fun _ => hf.bind fun _ => hg.map _).map _

namespace ReproofResults
theorem treeCompiler_onTree {X W Ω Msg C A P B L V Z : Type} {Nd : ℕ → Type} [AddCommGroup A]
    [AddCommGroup V] [AddCommGroup L] [Fintype (Nd 0)] [Inhabited Z] (I : IOP X W Ω Msg C (Nd 0) A)
    (G : Forest Nd B L V Z) {t : ℕ} (one : 0 < I.n ∧ ∀ j, I.rnd j = 0)
    (few : ∀ x m c, (univ.filter (I.opened x m c)).card ≤ t) (Good h H' Out' key shift salt cap) :
    OnTree I (treeCompiler (P := P) I G Good h H' Out' key shift salt cap) G t :=
  ⟨one, few, ⟨H', fun _ _ _ _ _ _ => rfl⟩, ⟨Out', fun _ _ _ _ _ _ => rfl⟩⟩

theorem sealAll_pwi {X W A C J : Type} [Zero A] (R : X → W → Prop) (enc : W → A) (Good) :
    (sealAll C J R enc).PWI Good := fun _ _ _ _ _ _ _ _ => rfl

section oneSlot
variable {F P V' Z' : Type} [Field F] [AddCommGroup V'] (h' : (Fin 1 → F) × V' → Z')
  (G : F → (Unit → Trip F F P 1 × F × F) → (V' →+ Fin 1 → F) → (Fin 1 → F) → Z' → List (F × F) → F)
  (τ : Law (V' →+ Fin 1 → F))
theorem oneSlot_degree (d) : MultiAffine ((oneSlot P h' G τ).E d) := fun ρ i t => by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp only [oneSlot, Function.update_self]; ring
theorem oneSlot_mle (ρ) : mle (oneSlot P h' G τ).μ ρ = ρ 0 := by simp [mle, oneSlot, sum_cube_one]
theorem oneSlot_check (t) : (oneSlot P h' G τ).Check t ↔ (t.1 = true → t.2.2.2.2 = t.2.2.2.1 0) := by
  obtain ⟨b, x, π, ρ, y⟩ := t
  cases b <;> simp [Circuit.Check, Circuit.TrueClaim, oneSlot, sum_cube_one, bits]
theorem oneSlot_pad [Finite F] [Finite V'] (hτ : Universal τ) : (oneSlot P h' G τ).PadDraws :=
  ⟨hτ, Or.inr (map_id' _)⟩
end oneSlot

section ligero
/-- The IOP of Section 6 over 64-bit words, with leaves of 54 words, compiled with a Hankel key and
no shift: 2^-149.5 √Q on independent salts and 2^-148.5 √Q with the generator, for all hashes. -/
theorem ligero_at_sizes {P : Type} (S : Inst Word (Fin 26)) (hI : S.I.Nonempty)
    (hL : Disjoint S.I S.L) (ht : S.t = 56) (hN : S.L.card = 56 * 2 ^ 12)
    (φ : (Fin 54 → Word) ≃+ Inst.Col Word (Fin 26)) (Y : Layout S.L) (node root h H' Out') (Q : ℕ) :
    let G := Y.forest node root
    let K := treeCompiler (Nd := Nodes S.L) (P := P) S.iop G (fun _ _ => True) h H' Out'
      (hankelKey 9 φ) (ret 0) (unif Salt) 4
    (∀ Adv, adv (game Adv (proveAll S.iop K) Q false) (game (R := S.Rel) Adv (proveAll S.iop K) Q true)
      ≤ √(Q / 2 ^ 299)) ∧ ∀ Adv,
    let g := game (R := S.Rel) Adv (fun x w =>
      first ((K.key.bind fun T => attemptS S.iop K G.gen T x w).map (K.result x)) 4) Q
    adv (g false) (g true) ≤ √(Q / 2 ^ 297) := by
  intro G K
  have hJ : Nat.card S.L = 56 * 2 ^ 12 := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hN]
  have hD : Draws S.iop K (Nat.card Salt : ℝ)⁻¹ := ⟨hankelKey_universal _ _,
    fun s => (w_unif s).le, Or.inr ⟨fun _ => rfl, fun _ w ζ _ => S.leaf_unif hI hL (by omega) w ζ⟩⟩
  refine ⟨fun Adv => wi_at_sizes S.iop K hJ rfl (S.pwi hI hL) hD Adv Q, fun Adv =>
    tree_at_sizes Y node root S.iop K hJ rfl (treeCompiler_onTree (Nd := Nodes S.L) S.iop G
      ⟨Nat.succ_pos 2, fun _ => rfl⟩ (fun x m c => ?_) _ _ _ _ _ _ _ _) (S.pwi hI hL) rfl hD Adv Q⟩
  cases c with
  | nil => rw [filter_false_of_mem (by rintro _ _ ⟨_, _, e, -⟩; cases e)]; simp
  | cons c₂ c =>
    refine (card_le_card (t := univ.image c₂.2) fun ζ hζ => ?_).trans
      (card_image_le.trans (by simp [ht]))
    obtain ⟨_, _, e, q, rfl⟩ := (mem_filter.mp hζ).2
    obtain ⟨rfl, -⟩ := List.cons.inj e
    exact mem_image_of_mem _ (mem_univ q)

/-- these sizes occur, for a relation a * b = 0 with two witnesses and a non-witness -/
theorem ligero_sizes_exist : ∃ S : Inst Word (Fin 26), S.I = {0} ∧ Disjoint S.I S.L ∧ S.t = 56 ∧
    S.L.card = 56 * 2 ^ 12 ∧ Nonempty ((Fin 54 → Word) ≃+ Inst.Col Word (Fin 26)) ∧
    Nonempty (Layout S.L) ∧
    ∀ a b, S.Rel 0 (fun p _ => if p.1 = 0 then a else b) ↔ a * b = 0 := by
  have := Fintype.ofFinite Word
  obtain ⟨L, h1, h2⟩ := exists_subset_card_eq (s := (univ : Finset Word).erase 0) (n := 56 * 2 ^ 12)
    (by rw [card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card, card_word]; norm_num)
  refine ⟨⟨{0}, L, 56, 1, fun _ p _ => if p = (2, 0) then 1 else 0⟩, rfl,
    disjoint_singleton_left.mpr fun h => by simpa using h1 h, rfl, h2,
    ⟨(LinearEquiv.ofFinrankEq (R := Word) _ _ (by simp)).toAddEquiv⟩,
    layout_exists _ (by rw [Nat.card_eq_fintype_card, Fintype.card_coe, h2]), fun a b => ?_⟩
  simp [Inst.Rel, ext3]
end ligero

/-- The hypotheses of ul_at_sizes hold together: the one-slot circuit, an IOP that seals its witness,
a 256-bit nonce, and draws of 24,017 words.  A fresh input and a re-proof input are both valid. -/
theorem example_ul_sizes {J P : Type} [Fintype J] (hJ : Nat.card J = 56 * 2 ^ 12) (Y : Layout J)
    (π : P) (h' : _ → Digest) (G enc) (node root : (Fin 4 → Word) → _) (h H' Out' : (Fin 4 → Word) → _) :
    let c := oneSlot P h' G (hankelKey 9 (AddEquiv.refl (Fin 1 → Word)))
    let I := sealAll Word (Nodes J 0) c.Holds enc
    let K := fun ν => treeCompiler I (Y.forest (node ν) (root ν)) (fun _ _ => True) (h ν) (H' ν)
      (Out' ν) (hankelKey 9 (AddEquiv.refl (Fin 54 → Word))) (unif _) (unif Salt) 1
    c.Valid 1 (fun _ => (false, 0, π, 0, 0), (1, 1)) ∧ c.Valid 1 (fun _ => (true, 1, π, 1, 1), 0) ∧
    ∃ a : (Word × _) × ℕ → (Fin 24017 → Word) → Option _,
      (∀ x u i, (unif _).map (a ((x, u), i)) = (unif _).bind fun ν =>
        c.deriveS I (K ν) (fun _ a => a) (Y.forest (node ν) (root ν)).gen x u) ∧
      ∀ (F₁ : _ → Fin 4 → Word) F₂ Adv (Q : ℕ),
        let g := game (R := c.Valid) Adv (fun x u => hedged F₁ F₂ a (fun i => ((x, u), i)) 4) Q
        adv (g false) (g true) ≤ √(Q / 2 ^ 297) := by
  intro c I K
  have d : ∀ q : (Word × _) × ℕ, Drawn (Fin 24017 → Word) ((unif _).bind fun ν =>
      c.deriveS I (K ν) (fun _ a => a) (Y.forest (node ν) (root ν)).gen q.1.1 q.1.2) := fun q => by
    have u : Drawn Unit (ret ()) := Drawn.ret _
    have z : Drawn Unit (ret (0 : Fin 1 → Word)) := Drawn.ret _
    have s : Drawn (Fin 1 → Fin 54 → Word) (pi fun _ : Fin 1 => unif (Fin 54 → Word)) :=
      pi_unif (A := fun _ : Fin 1 => Fin 54 → Word) ▸ Drawn.unif
    have k : ∀ a, Drawn (Fin (a + 9 - 1) → Word) (hankelKey 9 (AddEquiv.refl (Fin a → Word))) :=
      fun a => Drawn.unif.map _
    refine (Drawn.unif.bind fun ν => drawn_deriveS c I (K ν) _ _ _ _ (k 1) z (k 54) (fun _ _ => u) s
      (forest_seed Y _ _)).of_card ?_
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_unique, ← pow_mul, ← pow_add,
      mul_one, one_mul]
  choose a ha using d
  refine ⟨⟨fun _ => (oneSlot_check _ _ _ _).mpr (by simp), Or.inl (by simp)⟩,
    ⟨fun _ => (oneSlot_check _ _ _ _).mpr (by simp), Or.inr rfl⟩, a, fun x u i => ha _,
    fun F₁ F₂ Adv Q => ul_at_sizes Y c hJ I _ _ K node root (oneSlot_degree _ _ _) (fun _ _ _ h => h)
      (oneSlot_pad _ _ _ (hankelKey_universal _ _)) (fun _ => sealAll_pwi _ _ _) (fun _ => rfl)
      (fun _ => ⟨hankelKey_universal _ _, fun s => (w_unif s).le, Or.inl rfl⟩)
      (fun _ => treeCompiler_onTree _ _ ⟨Nat.one_pos, fun _ => rfl⟩ (fun _ _ _ => by simp [I, sealAll])
        _ _ _ _ _ _ _ _) F₁ F₂ a _ (fun x u i _ => ha _) Adv Q⟩

/-- The hypotheses of branch_wi_closed hold together, with 576-bit salts, 256-bit digests and a
512-bit string ω, for any guard that the null triple meets with some data v: for all hashes the
advantage in telling Derive from Sim is at most 2^-159 √Q + 2^-256. -/
theorem example_branch {P Dv : Type} (π : P) (h'' : (Fin 8 → Word) → Digest) (h' : _ → Digest)
    (G enc h H Out) (Ψ : Word → (Unit → Bool × Word) → Dv → Prop) (v : Dv)
    (hΨ : ∀ x, Ψ x (fun _ => (false, 0)) v) :
    let c := (oneSlot P h' G (hankelKey 9 (AddEquiv.refl (Fin 1 → Word)))).branch h'' Ψ
    let b := fun ω => (c ω).plainBlock (oneSlot_degree h' G (hankelKey 9 (AddEquiv.refl _)))
    let K : Compiler _ Unit Unit Unit (Fin 1 → Word) Salt Digest P :=
      ⟨fun _ _ => True, h, H, Out, hankelKey 9 (AddEquiv.refl _), unif _, unif _, 1⟩
    let der := fun ω => (c ω).derive (sealAll Unit Unit ((c ω).Rstar (b ω)) enc) K
      fun st a => (a, wiresOf ((b ω).inp st a) (b ω).gs)
    let ω' := fun ω => Classical.epsilon fun a => a ≠ ω ∧ h'' a = h'' ω
    ∀ (Adv : ∀ ω, Adversary {q : Word × _ // (c ω).Valid q.1 q.2} _) (Q : ℕ),
    adv ((unif _).bind fun ω => (Adv ω).play (fun q => der ω q.1.1 q.1.2) Q [])
        ((unif _).bind fun ω => (Adv ω).play
          (fun q => der ω q.1.1 (fun _ => (false, 0, π, 0, 0), .inr (v, ω' ω))) Q [])
      ≤ √(Q / 2 ^ 318) + 1 / 2 ^ 256 := by
  intro c b K der ω' Adv Q
  refine (branch_wi_closed h'' (fun _ => oneSlot P h' G _) (fun _ => Ψ) b _ (fun _ => K)
    (fun _ _ _ _ h => h)
    (fun _ => oneSlot_pad _ _ _ (hankelKey_universal _ _)) (fun _ => sealAll_pwi _ _ _)
    (m := (Nat.card Salt : ℝ)⁻¹)
    (fun _ => ⟨hankelKey_universal _ _, fun s => (w_unif s).le, Or.inl rfl⟩)
    (fun _ => cap_bounds_attempts _ _) (Nat.cast_nonneg _) _ (fun _ => v)
    (fun _ => ⟨(oneSlot_check _ _ _ _).mpr (by simp), hΨ⟩) _
    (fun _ e => Classical.epsilon_spec e) Adv Q).trans ?_
  rw [card_digest, card_words, card_words]
  refine add_le_add (Real.sqrt_le_sqrt ?_) (by norm_num)
  simp only [Circuit.checked, K, Fintype.card_unit]
  push_cast; linarith [Nat.cast_nonneg (α := ℝ) Q]

/-- Both guards meet hΨ of example_branch, and they differ: a second preimage with the slot in use
is a valid input for every statement under the prototype's guard, and for none under the other.
On this circuit the prototype's guard refuses nothing; branch_overrides gives its general form. -/
theorem example_guards {P S : Type} (π : P) (h'' : S → Digest) (h' : _ → Digest) (G) (ω ω' : S)
    (e : ω' ≠ ω ∧ h'' ω' = h'' ω) (x : Word) :
    let c := oneSlot P h' G (hankelKey 9 (AddEquiv.refl (Fin 1 → Word)))
    Circuit.Unused x (fun _ : Unit => (false, 0)) () ∧ c.Overrides x (fun _ => (false, 0)) 0 ∧
    (c.branch h'' c.Overrides ω).Valid x (fun _ => (true, 1, π, 1, 1), .inr (0, ω')) ∧
    ¬ (c.branch h'' Circuit.Unused ω).Valid x (fun _ => (true, 1, π, 1, 1), .inr ((), ω')) :=
  ⟨fun _ => rfl, ⟨0, Or.inl (by simp)⟩,
    ⟨fun _ => (oneSlot_check h' G (hankelKey 9 (AddEquiv.refl _)) (true, 1, π, 1, 1)).mpr (by simp),
      ⟨1, Or.inr rfl⟩, e⟩,
    fun h => Bool.noConfusion (h.2.1 ())⟩
end ReproofResults
end Reproofs
