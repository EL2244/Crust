import ThreeXors.Background.Library
import ThreeXors.Background.Garbling.MaskedGateRows
import ThreeXors.IndependentFactors.RunningTime.RootClassesAndColors
import ThreeXors.ThreeObjects.HintProblem.ReductionsBetweenHintProblems

/-! # Garbling the circuit of the hint problem

The reduction of Lemma 16.10. To make the labels shallow, garble their circuit once, in Yao's way. The new hidden bits
are what the evaluator learns: the value of each gate and the key for that value. The active row of a gate encrypts the
selected labels of these new bits. Whoever knows all hidden bits can open all active rows in parallel (`openRows'`), so
each new label costs one decryption.

The inactive rows look uniform (`inactive_rows_look_uniform`). So a garbling (`garble'`) looks like an instance of the
new hint problem, and a solver for that problem solves the original one (`solved_of_solved_garbling`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

/-- What a row encrypts: a label for the value of the gate (`none`) and a label for each bit of its key. -/
abbrev Labels (lam : ℕ) : Type := Option (Fin lam) → V lam

variable {X I Γ : Type} {lam : ℕ} (N : Net X I Γ (I × Option (Fin lam))) (pad : V lam → Row Γ × F2 → Labels lam)

/-- The position among the new hidden bits of the value (`none`) or a key bit of the node `u`. For an input node these
are the values of output gates, since the circuit outputs each of its hidden bits with its selected label. -/
def place (u : I ⊕ Γ) (o : Option (Fin lam)) : Γ × Option (Fin lam) := u.elim (fun i => (N.out (i, o), none)) (·, o)

/-- The message of the row `τ`: from the matrix `L`, the labels for the value that the gate has in this row and for the
bits of the key `k` of that value. `g` holds the bits that are written into the truth tables. -/
def rowLabels (L : Γ × Option (Fin lam) → F2 → V lam) (g : X → F2) (k : F2 → V lam) (τ : Row Γ) : Labels lam :=
  let θ := (N.table τ.1 τ.2.1 τ.2.2).elim id g
  fun o => L (τ.1, o) (o.elim θ (k θ))

end Pke.Keys

namespace Pke.WeakPrfs
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors

/-- A form of Lemma 16.8. Each message `p` is encrypted under the key `own p` at an address of its own, and depends only
on keys of smaller rank. Then the ciphertexts look uniform, even next to the evaluation points `G` of all keys. -/
theorem acyclic_encryptions_look_uniform {α β ι K Ad Post : Type} [Bits α] [Bits β] [Fintype ι] [Finite K] [Nonempty K]
    [Finite Ad] [Finite Post] [AddCommGroup α] [LinearBits α] [Finite α] {s : ℕ} {ε : ℝ} {F : ι → K → Ad → α}
    {G : ι → K → β} (h : ∀ i, (law fun k => (G i k, F i k)) ≈[s, ε] law fun p : K × (Ad → α) => (G i p.1, p.2))
    (rk : ι → ℕ) (own : Post → ι) {ad : Post → Ad}
    (hinj : Function.Injective fun p => (own p, ad p)) {g : (ι → K) → Post → α}
    (hdep : ∀ p k k', (∀ j, rk j < rk (own p) → k j = k' j) → g k p = g k' p) :
    (law fun k : ι → K => (fun i => G i (k i), fun p => g k p + F (own p) (k (own p)) (ad p))) ≈[s, Fintype.card ι * ε]
      law fun p : (ι → K) × (Post → α) => (fun i => G i (p.1 i), p.2) := by
  classical
  -- Group the ciphertexts by their key. For fixed keys of smaller rank, a group is a fixed message plus a pad.
  have tri := Indist.triangular (K := fun _ => K) (K' := fun i => K × ({p // own p = i} → α))
    (A := fun i => β × ({p // own p = i} → α)) rk (e := fun _ => ε) (s := s)
    (P := fun k i => (G i (k i), fun p => g k p.1 + F i (k i) (ad p.1))) (Y := fun i c => (G i c.1, c.2))
    (fun i k k' h1 h2 => by
      rw [h1]
      exact Prod.ext rfl (funext fun p => congrArg (· + _) (hdep p.1 k k' fun j hj => h2 j (p.2 ▸ hj))))
    fun i k => by
      have same (c) (p : {p // own p = i}) : g (Function.update k i c) p.1 = g k p.1 :=
        hdep _ _ _ fun j hj => Function.update_of_ne (by rintro rfl; exact (p.2 ▸ hj).false) ..
      simp only [same, Function.update_self]
      have inj : Function.Injective fun p : {p // own p = i} => ad p.1 := fun p p' e =>
        Subtype.ext (hinj (Prod.ext (p.2.trans p'.2.symm) e))
      have := (h i).map_shift (f := fun y : β × (Ad → α) => (y.1, fun p : {p // own p = i} => g k p.1 + y.2 (ad p.1)))
        (by fun_prop)
      rw [law_map, law_map] at this
      refine (this.trans (.of_eq ?_)).mono le_rfl (add_zero _).le
      exact law_comp_snd (e := fun (_ : K) (u : Ad → α) (p : {p // own p = i}) => g k p.1 + u (ad p.1))
        (fun _ => (law_comp (law_restrict inj) fun u => (fun p : {p // own p = i} => g k p.1) + u).trans
          (law_add_left _))
        fun c : K × ({p // own p = i} → α) => (G i c.1, c.2)
  -- Put the ciphertexts back in their places.
  have := tri.map_proj (f := fun y : ∀ i, β × ({p // own p = i} → α) =>
    (fun i => (y i).1, fun p => (y (own p)).2 ⟨p, rfl⟩)) (by fun_prop)
  rw [law_map, law_map, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  refine (this.trans (.of_eq ?_)).mono le_rfl (add_zero _).le
  have bij : Function.Bijective fun y : ∀ i, K × ({p // own p = i} → α) =>
      ((fun i => (y i).1, fun p => (y (own p)).2 ⟨p, rfl⟩) : (ι → K) × (Post → α)) :=
    Function.bijective_iff_has_inverse.2 ⟨fun z i => (z.1 i, fun p => z.2 p.1), fun y => funext fun i =>
      Prod.ext rfl (funext fun ⟨p, hp⟩ => by subst hp; rfl), fun _ => rfl⟩
  exact law_comp (law_bijective bij) fun p : (ι → K) × (Post → α) => (fun i => G i (p.1 i), p.2)

section Rows
variable {X I Γ O K M Hl : Type}

/-- The evaluation points of the two pads of each row, which are published with the row. -/
def helpers (N : Net X I Γ O) (H : K → Row Γ × F2 → Hl) (key : I ⊕ Γ → F2 → K) (τ : Row Γ) : Hl × Hl :=
  (H (key (N.left τ.1) τ.2.1) (τ, 0), H (key (N.right τ.1) τ.2.2) (τ, 1))

variable [AddCommGroup M] {N : Net X I Γ O} {pad : K → Row Γ × F2 → M} {H : K → Row Γ × F2 → Hl}

/-- Fix the values `ν` of the nodes and their active keys `κ`. The inactive rows of a garbling look uniform, even next
to the active rows and all evaluation points. Each inactive row is charged to the earliest predecessor whose inactive
key it uses, which avoids cycles. -/
theorem inactive_rows_look_uniform [Fintype I] [Fintype Γ] [DecidableEq Γ] [Finite K] [Nonempty K] [Bits M]
    [LinearBits M] [Finite M] [Bits Hl] (ne : ∀ w, N.left w ≠ N.right w)
    (acyclic : ∃ rk : Γ → ℕ, ∀ w w', N.left w = .inr w' ∨ N.right w = .inr w' → rk w' < rk w) {s : ℕ} {ε : ℝ}
    (secure : (law fun k => (H k, pad k)) ≈[s, ε] law fun p : K × (Row Γ × F2 → M) => (H p.1, p.2))
    (ν : I ⊕ Γ → F2) (κ : I ⊕ Γ → K) {msg : (F2 → K) → Row Γ → M} {live : Γ → M}
    (hmsg : ∀ k w, k (ν (.inr w)) = κ (.inr w) → msg k (activeRow N ν w) = live w) :
    (law fun k => (helpers N H (plant₂ κ ν k),
      masked N pad (plant₂ κ ν k) fun τ => msg (plant₂ κ ν k (.inr τ.1)) τ)) ≈[s, Fintype.card (I ⊕ Γ) * ε]
      law fun p : (I ⊕ Γ → F2 → K) × (Row Γ → M) => (helpers N H (plant₂ κ ν p.1), fun τ =>
        if τ = activeRow N ν τ.1 then masked N pad (fun v _ => κ v) (fun τ => live τ.1) τ else p.2 τ) := by
  -- Number the nodes so that each gate comes after its predecessors.
  obtain ⟨rk, hrk⟩ := acyclic
  obtain ⟨e, he⟩ := exists_equivFin_lt_of_rank_lt (α := I ⊕ Γ) (Sum.elim 0 (rk · + 1))
  have before (w v) (hv : N.left w = v ∨ N.right w = v) : e v < e (.inr w) := by
    rcases v with i | w'
    exacts [he _ _ (Nat.succ_pos _), he _ _ (Nat.succ_lt_succ (hrk w w' hv))]
  have key_congr (k k' v a) (hk : a = ν v ∨ k v = k' v) : plant₂ κ ν k v a = plant₂ κ ν k' v a := by
    rcases hk with hk | hk <;> simp [plant₂, hk]
  have key_idle (k v a) (ha : a ≠ ν v) : plant₂ κ ν k v a = k v (ν v + 1) := by
    rw [F2.add_one_eq_of_ne ha, plant₂, ite_eq_right ha]
  -- The owner of a row is the earliest predecessor whose inactive key it uses. `first` says that this is the left one.
  let first (τ : Row Γ) : Prop :=
    τ.2.2 = ν (N.right τ.1) ∨ τ.2.1 ≠ ν (N.left τ.1) ∧ e (N.left τ.1) < e (N.right τ.1)
  have one (v : I ⊕ Γ) : (law fun k : F2 → K => (H (k (ν v + 1)), pad (k (ν v + 1)))) ≈[s, ε]
      law fun p : (F2 → K) × (Row Γ × F2 → M) => (H (p.1 (ν v + 1)), p.2) := by
    have u := law_apply (K := fun _ : F2 => K) (ν v + 1)
    rw [law_comp u fun k => (H k, pad k),
      law_comp_fst (fun _ => u) fun p : K × (Row Γ × F2 → M) => (H p.1, p.2)]
    exact secure
  -- Apart from the pad of its owner, a row depends only on active keys and on later nodes. So Lemma 16.8 applies.
  have main := acyclic_encryptions_look_uniform one
    (fun v => (e v).rev) (fun τ : Row Γ => if first τ then N.left τ.1 else N.right τ.1)
    (ad := fun τ => (τ, if first τ then 0 else 1)) (fun _ _ e => congrArg (·.2.1) e)
    (g := fun k τ => msg (plant₂ κ ν k (.inr τ.1)) τ + if first τ then pad (plant₂ κ ν k (N.right τ.1) τ.2.2) (τ, 1)
      else pad (plant₂ κ ν k (N.left τ.1) τ.2.1) (τ, 0)) fun τ k k' hk => by
        simp only [← Fin.lt_def, Fin.rev_lt_rev] at hk
        rw [show plant₂ κ ν k (.inr τ.1) = plant₂ κ ν k' (.inr τ.1) from
          funext fun a => key_congr k k' _ a (.inr (hk _ (before _ _ (by split_ifs <;> simp))))]
        split_ifs at hk ⊢ with hτ
        · rw [key_congr k k' _ _ (hτ.imp_right fun lt => hk _ lt.2)]
        · rw [key_congr k k' _ _ (or_iff_not_imp_left.2 fun ha => hk _
            ((le_of_not_gt fun lt => hτ (.inr ⟨ha, lt⟩)).lt_of_ne (e.injective.ne (ne _).symm)))]
  -- Put back the active rows and the evaluation points of the active keys, which are constants.
  have := Indist.map_proj main (f := fun y : (I ⊕ Γ → Row Γ × F2 → Hl) × (Row Γ → M) =>
    (helpers N id (plant₂ (fun v => H (κ v)) ν fun v _ => y.1 v), fun τ =>
      if τ = activeRow N ν τ.1 then masked N pad (fun v _ => κ v) (fun τ => live τ.1) τ else y.2 τ))
    (.prodMk (by unfold helpers; simp only [id]; fun_prop) (by fun_prop))
  have hel (k : I ⊕ Γ → F2 → K) : helpers N id (plant₂ (fun v => H (κ v)) ν fun v _ => H (k v (ν v + 1))) =
      helpers N H (plant₂ κ ν k) := by
    funext τ
    rw [← plant₂_idle κ]
    simp only [helpers, apply_plant₂ H, id]
  rw [law_map, law_map] at this
  simp only [hel] at this
  -- The left side is now the real garbling, row by row.
  refine (congrArg (· ≈[s, Fintype.card (I ⊕ Γ) * ε] _) (law_congr fun k => ?_)).mp this
  refine congrArg (helpers N H (plant₂ κ ν k), ·) (funext fun τ => Eq.symm ?_)
  split_ifs with active hτ
  · have values : τ.2.1 = ν (N.left τ.1) ∧ τ.2.2 = ν (N.right τ.1) :=
      ⟨congrArg (·.2.1) active, congrArg (·.2.2) active⟩
    simp only [masked, ← hmsg (plant₂ κ ν k (.inr τ.1)) τ.1 (ite_eq_left rfl), ← active]
    simp only [plant₂, values, ite_true]
  · rw [← key_idle k _ _ (hτ.elim (fun hb ha => active (Prod.ext rfl (Prod.ext ha hb))) And.left), masked,
      add_right_comm]
  · rw [← key_idle k _ _ fun hb => hτ (.inl hb), masked]

end Rows

variable {X I Γ Hl Ω : Type} {lam : ℕ} (N : Net X I Γ (I × Option (Fin lam))) (dec : V lam → Hl → Labels lam)

/-- The new labels φ of Lemma 16.10. From the hidden bits it reads the values and keys of the two predecessors of a
gate, and decrypts the row that they select. The public parameter consists of the evaluation points and the encrypted
rows. -/
def openRows' (p : ((Row Γ → Hl × Hl) × (Row Γ → Labels lam)) × (Γ × Option (Fin lam) → F2))
    (v : Γ × Option (Fin lam)) : V lam :=
  (p.1.2 (activeRow N (fun u => p.2 (place N u none)) v.1) +
    dec (fun j => p.2 (place N (N.left v.1) (some j))) (p.1.1 (activeRow N (fun u => p.2 (place N u none)) v.1)).1 +
    dec (fun j => p.2 (place N (N.right v.1) (some j))) (p.1.1 (activeRow N (fun u => p.2 (place N u none)) v.1)).2) v.2

variable (H : Ω × V lam → Row Γ × F2 → Hl)

/-- The instance that the reduction outputs: the evaluation points and encrypted rows of a garbling under the extended
keys `key`, with the matrix `L` of new labels. -/
def garble' (L : Γ × Option (Fin lam) → F2 → V lam) (g : X → F2) (key : I ⊕ Γ → F2 → Ω × V lam) :
    ((Row Γ → Hl × Hl) × (Row Γ → Labels lam)) × (Γ × Option (Fin lam) → F2 → V lam) :=
  ((helpers N H key, masked N (fun k q => dec k.2 (H k q)) key
    fun τ => rowLabels N L g (fun a => (key (.inr τ.1) a).2) τ), L)

variable {dec H} [Fintype Γ] [Bits Hl] [Finite X] [Fintype I]

/-- For fixed coins the garbling is a small circuit in the original instance, whose labels serve as the keys of the
input nodes. -/
theorem hasCirc_garble' {t : ℕ} (shift : ∀ ω, IsShift fun k => H (ω, k))
    (h : ∀ ω, LocalCirc (fun k q => dec k (H (ω, k) q)) t) (L : Γ × Option (Fin lam) → F2 → V lam)
    (K : Γ → F2 → V lam) (W : I ⊕ Γ → F2 → Ω) :
    HasCirc (fun p : (X → F2) × (I → F2 → V lam) => garble' N dec H L p.1 fun u a => (W u a, Sum.elim p.2 K u a))
      (len (Row Γ → Hl × Hl) + len (Row Γ → Labels lam) * (2 * t + 8)) := by
  have key (u : I ⊕ Γ) (a) : IsProj fun p : (X → F2) × (I → F2 → V lam) => Sum.elim p.2 K u a := by
    cases u <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  refine IsProj.comp_circ (g := (·, L)) (by fun_prop) (HasCirc.prodMk (IsShift.hasCirc (.pi fun τ => .prodMk
    ((IsShift.apply _).comp ((shift _).comp (key _ _).isShift))
    ((IsShift.apply _).comp ((shift _).comp (key _ _).isShift)))) (LocalCirc.hasCirc (.pi fun τ => ?_)))
  have pads (u : I ⊕ Γ) (a q) : LocalCirc (fun p : (X → F2) × (I → F2 → V lam) =>
      dec (Sum.elim p.2 K u a) (H (W u a, Sum.elim p.2 K u a) q)) t :=
    (IsProj.apply q).comp_local ((h (W u a)).comp_proj (key u a))
  have table : HasCirc (fun p : (X → F2) × (I → F2 → V lam) => (N.table τ.1 τ.2.1 τ.2.2).elim id p.1) 0 := by
    rcases N.table τ.1 τ.2.1 τ.2.2 with c | r
    exacts [(IsProj.const c).hasCirc, ((IsProj.apply r).comp IsProj.id.fst).hasCirc]
  refine (((LocalCirc.cases (f := fun θ _ o => L (τ.1, o) (o.elim θ (K τ.1 θ))) table fun θ =>
    (IsProj.const _).localCirc (s := 0)).add (pads _ _ _)).add (pads _ _ _)).mono ?_
  simp only [ZMod.card, len_F2]
  omega

variable {N} {f : (X → F2) × (I → F2) → I → V lam} [Finite Ω] [Nonempty Ω]

/-- **Lemma 16.10(b).** A solver for the hint problem of the new labels gives one for the map `f` that the circuit `N`
computes. Once its inactive rows are uniform, a garbling is an instance of the new problem with the same hidden bit. -/
theorem solved_of_solved_garbling (hN : N.Computes fun g x q => q.2.elim (x q.1) (f (g, x) q.1)) {s t Z : ℕ} {ε η : ℝ}
    (secure : (law fun k => (H k, fun q => dec k.2 (H k q))) ≈[s, ε]
      law fun p : (Ω × V lam) × (Row Γ × F2 → Labels lam) => (H p.1, p.2))
    (shift : ∀ ω, IsShift fun k => H (ω, k)) (circ : ∀ ω, LocalCirc (fun k q => dec k (H (ω, k) q)) t)
    {i₀ : I} (hZ : Z ≤ s) (h : Solved (openRows' N dec) (place N (.inl i₀) none) Z η) :
    Solved f i₀ (Z + (len (Row Γ → Hl × Hl) + len (Row Γ → Labels lam) * (2 * t + 8)))
      (η - Fintype.card (I ⊕ Γ) * ε) := by
  classical
  refine h.of_reduction hZ (Ξ := (I ⊕ Γ → Ω) × (Γ → V lam) × (Γ × Option (Fin lam) → V lam) ×
      (I ⊕ Γ → F2 → Ω × V lam) × (Row Γ → Labels lam))
    (fun ω : (I ⊕ Γ → F2 → Ω) × _ × _ => hasCirc_garble' N shift circ ω.2.1 ω.2.2 ω.1) fun g x => ?_
  -- The new hidden bits `c` are the values `ν` of the gates and their active keys `κ`.
  obtain ⟨val, hval, out⟩ := hN.value g x
  let ν := Sum.elim x val
  let κ (A : Γ → V lam) := Sum.elim (f (g, x)) A
  let κ' (W : I ⊕ Γ → Ω) (A : Γ → V lam) (u) : Ω × V lam := (W u, κ A u)
  let c (A : Γ → V lam) (v : Γ × Option (Fin lam)) : F2 := v.2.elim (val v.1) (A v.1)
  have listed (A u o) : c A (place N u o) = o.elim (ν u) (κ A u) := by
    cases u
    exacts [(congrFun out (_, o)).symm, rfl]
  -- The new parameter `ρ` has uniform inactive rows, and its active rows decrypt to the selected labels `y`.
  let ρ (W A) (y : Γ × Option (Fin lam) → V lam) (p : (I ⊕ Γ → F2 → Ω × V lam) × (Row Γ → Labels lam)) :
      (Row Γ → Hl × Hl) × (Row Γ → Labels lam) :=
    (helpers N H (plant₂ (κ' W A) ν p.1), fun τ => if τ = activeRow N ν τ.1 then
      masked N (fun k q => dec k.2 (H k q)) (fun v _ => κ' W A v) (fun τ o => y (τ.1, o)) τ else p.2 τ)
  have opened (W A y u) : openRows' N dec (ρ W A y u, c A) = y := funext fun v => by
    simp only [openRows', listed, Option.elim_none, Option.elim_some, ρ, masked, activeRow, ite_true, helpers, plant₂,
      κ']
    rw [add_assoc, add_assoc fun o => y (v.1, o)]
    exact congrFun (LinearBits.add_add_cancel_right ..) v.2
  refine ⟨fun ξ => (ρ ξ.1 ξ.2.1 ξ.2.2.1 ξ.2.2.2, c ξ.2.1), fun ξ => listed ξ.2.1 (.inl i₀) none, ?_⟩
  simp only [opened]
  -- In the real garbling, draw the active keys and labels first and the inactive ones afterward.
  have real₀ (W : I ⊕ Γ → F2 → Ω) : (law fun p : (_ × _) × _ => garble' N dec H p.1.1 g fun u a =>
        (W u a, Sum.elim (plant₂ (f (g, x)) x p.2) p.1.2 u a)) =
      law fun q : _ × (_ × _) × _ => garble' N dec H (plant₂ q.2.1.2 (c q.1) q.2.1.1) g fun u a =>
        (W u a, plant₂ (κ q.1) ν q.2.2 u a) := by
    let G (L) (key : I ⊕ Γ → F2 → V lam) := garble' N dec H L g fun u a => (W u a, key u a)
    change (law fun p : (_ × _) × _ => G p.1.1 (Sum.elim (plant₂ (f (g, x)) x p.2) p.1.2)) =
      law fun q : _ × (_ × _) × _ => G (plant₂ q.2.1.2 (c q.1) q.2.1.1) (plant₂ (κ q.1) ν q.2.2)
    calc _ = law fun q : _ × _ × _ => G q.2.1 (Sum.elim (plant₂ (f (g, x)) x q.2.2) q.1) :=
          (law_equiv (Equiv.prodAssoc ..).symm _).symm.trans (law_left_comm _)
      _ = law fun q : (_ × _) × _ × _ =>
            G q.2.1 (Sum.elim (plant₂ (f (g, x)) x q.2.2) (plant₂ q.1.2 val q.1.1)) :=
          (law_comp_fst (fun _ => law_plant₂ val) _).symm
      _ = law fun q : _ × _ × _ => G q.2.1 (plant₂ (κ q.1) ν q.2.2) := by
          rw [← law_comp (law_of_surjective (AddMonoidHom.mk' (fun q : _ × _ × (I ⊕ Γ → F2 → V lam) =>
            ((fun w => q.2.2 (.inr w), q.1), q.2.1, fun i => q.2.2 (.inl i))) fun _ _ => rfl)
              fun p => ⟨(p.1.2, p.2.1, Sum.elim p.2.2 p.1.1), rfl⟩)]
          exact law_congr fun q => congrArg _ (funext fun u => by cases u <;> rfl)
      _ = _ := law_prod_congr fun A => (law_comp_fst (fun _ => law_plant₂ (c A)) _).symm
  -- Do the same for the coins of the evaluation points, which are part of the extended keys.
  let T := (Γ → V lam) × ((Γ × Option (Fin lam) → F2 → V lam) × (Γ × Option (Fin lam) → V lam))
  have join : Function.Bijective fun q : (I ⊕ Γ → Ω) × (Γ → V lam) × ((Γ × Option (Fin lam) → F2 → V lam) ×
      (Γ × Option (Fin lam) → V lam)) × (I ⊕ Γ → F2 → Ω × V lam) =>
      (((fun u a => (q.2.2.2 u a).1, q.1), q.2.1, q.2.2.1, fun u a => (q.2.2.2 u a).2) :
        ((I ⊕ Γ → F2 → Ω) × (I ⊕ Γ → Ω)) × (Γ → V lam) × ((Γ × Option (Fin lam) → F2 → V lam) ×
          (Γ × Option (Fin lam) → V lam)) × (I ⊕ Γ → F2 → V lam)) :=
    Function.bijective_iff_has_inverse.2 ⟨fun p => (p.1.2, p.2.1, p.2.2.1, fun u a => (p.1.1 u a, p.2.2.2 u a)),
      fun _ => rfl, fun _ => rfl⟩
  have real : (law fun p : ((I ⊕ Γ → F2 → Ω) × _ × _) × _ => garble' N dec H p.1.2.1 g fun u a =>
        (p.1.1 u a, Sum.elim (plant₂ (f (g, x)) x p.2) p.1.2.2 u a)) =
      law fun q : _ × _ × (_ × _) × _ => garble' N dec H (plant₂ q.2.2.1.2 (c q.2.1) q.2.2.1.1) g
        (plant₂ (κ' q.1 q.2.1) ν q.2.2.2) :=
    calc _ = law fun p : (I ⊕ Γ → F2 → Ω) × (_ × _) × _ => garble' N dec H p.2.1.1 g fun u a =>
            (p.1 u a, Sum.elim (plant₂ (f (g, x)) x p.2.2) p.2.1.2 u a) :=
          (law_equiv (Equiv.prodAssoc ..).symm _).symm
      _ = law fun q : (I ⊕ Γ → F2 → Ω) × _ × (_ × _) × _ =>
            garble' N dec H (plant₂ q.2.2.1.2 (c q.2.1) q.2.2.1.1) g fun u a =>
              (q.1 u a, plant₂ (κ q.2.1) ν q.2.2.2 u a) := law_prod_congr real₀
      _ = law fun q : ((I ⊕ Γ → F2 → Ω) × (I ⊕ Γ → Ω)) × _ × (_ × _) × _ =>
            garble' N dec H (plant₂ q.2.2.1.2 (c q.2.1) q.2.2.1.1) g fun u a =>
              (plant₂ q.1.2 ν q.1.1 u a, plant₂ (κ q.2.1) ν q.2.2.2 u a) :=
          (law_comp_fst (fun _ => law_plant₂ ν) _).symm
      _ = _ := by
          rw [← law_comp (law_bijective join)]
          refine law_congr fun q => congrArg _ (funext₂ fun u a => ?_)
          simp only [plant₂, κ']
          split_ifs <;> rfl
  -- Put the coins of the new instance in the same order.
  have ideal : (law fun p : (_ × _ × _ × _) × _ =>
        (ρ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2, plant₂ p.1.2.2.1 (c p.1.2.1) p.2)) =
      law fun q : _ × _ × (_ × _) × _ => (ρ q.1 q.2.1 q.2.2.1.2 q.2.2.2, plant₂ q.2.2.1.2 (c q.2.1) q.2.2.1.1) :=
    (law_equiv ⟨fun q : _ × _ × (_ × _) × _ => ((q.1, q.2.1, q.2.2.1.2, q.2.2.2), q.2.2.1.1),
      fun p => (p.1.1, p.1.2.1, (p.2, p.1.2.2.1), p.1.2.2.2), fun _ => rfl, fun _ => rfl⟩ _).symm
  -- Fix the active keys and all labels. The two sides now differ only in the inactive rows.
  rw [real, ideal]
  refine Indist.law_prod fun W => Indist.law_prod fun A => Indist.law_prod fun ⟨U, y⟩ => ?_
  refine (inactive_rows_look_uniform hN.ne hN.acyclic secure ν (κ' W A)
    (msg := fun k => rowLabels N (plant₂ y (c A) U) g fun a => (k a).2)
    (live := fun w o => y (w, o)) fun k w hk => funext fun o => ?_).map_proj (f := (·, plant₂ y (c A) U)) (by fun_prop)
  have value : (N.table w (ν (N.left w)) (ν (N.right w))).elim id g = val w := (hval w).symm
  simp only [rowLabels, activeRow, value]
  have hk' : (k (val w)).2 = A w := congrArg Prod.snd hk
  rw [hk']
  exact ite_eq_left rfl

end Pke.WeakPrfs
