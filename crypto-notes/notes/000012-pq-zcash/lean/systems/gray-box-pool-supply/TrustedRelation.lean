import OutputPrograms
open Finset QueryDatabase FeedForward
namespace GrayBox
variable {S Ak Kx J1 J2 K V E N : Type*} [Field K] [Field E] [AddCommGroup V] [Module K V]
  [AddCommGroup Ak] [Fintype J1] [Fintype J2] [AddCommGroup N] [Module K N]

/-- The fixed code, as far as the ledger's argument reads it: the embedding of ak, the packing of (V, a) into two
elements of E, the generator g that carries amounts, and the words eta(chi). -/
structure FixedCode (Ak J2 K V E N : Type*) [Field K] [AddCommGroup Ak] where
  (em : Ak →+ (J2 → K)) (pack : K × V → E × E) (g : K) (eta : E → N)
  (em_inj : Function.Injective em) (pack_inj : pack.Injective) (order : orderOf g = 2 ^ 64 - 1)

variable (f : FixedCode Ak J2 K V E N) (G : Prog S (S × Ak × Kx) (J1 → K) K V E N) (R : J1 ⊕ J2 → V)

/-- (z, Vv) is an opening of the record (chi, y) that the output o made. -/
def Opens (o : Out K V E) (chi : E) (z : S × Ak × Kx) (Vv : K) : Prop :=
  rowy f.pack (G.M0 z) (G.Mp z) Vv (G.addr f.em R z) chi = o.y f.pack chi

/-- The nullifier of the record at position i, under the keys z. -/
def nullifier (z : S × Ak × Kx) (i : Kˣ) (chi : E) : N := G.Nf (G.nk z.1) i + (i : K) • f.eta chi

/-- A ledger of nT accepted slots, each with the witness that Theorem 1 extracts. Inputs and outputs are named
by a slot and a bit. An output of an exit set has no position. -/
structure Ledger (nT : ℕ) where
  /-- the record challenge (chi, eta') of the slot's batch -/
  (chi : Fin nT → E) (eta' : Fin nT → N)
  (net : Fin nT → ℤ) (net_lt : ∀ j, |net j| < 2 ^ 53)
  /-- outputs: the committed words, the amount that the bits give, and the position of the record -/
  (out : Fin nT × Fin 2 → Out K V E) (val : Fin nT × Fin 2 → ℕ) (pos : Fin nT × Fin 2 → Option Kˣ)
  (val_lt : ∀ o, val o < 2 ^ 52) (out_V : ∀ o, (out o).Vv = f.g ^ val o)
  (pos_inj : ∀ o o' i, pos o = some i → pos o' = some i → o = o')
  /-- inputs: keys, value, the dummy bit and the nullifier that is shown -/
  (z : Fin nT × Fin 2 → S × Ak × Kx) (Vv : Fin nT × Fin 2 → K) (dummy : Fin nT × Fin 2 → Bool) (nf : Fin nT × Fin 2 → N)
  (dummy_V : ∀ i, dummy i = true → Vv i = 1)
  /-- a dummy shows a constant that its witness fixes, plus eta' -/
  (base : Fin nT × Fin 2 → N) (dummy_nf : ∀ i, dummy i = true → nf i = base i + eta' i.1)
  /-- a real input opens the record at some position, and shows that record's nullifier -/
  (real : ∀ i, dummy i = false → ∃ o p, pos o = some p ∧ Opens f G R (out o) (chi o.1) (z i) (Vv i) ∧
    nf i = nullifier f G (z i) p (chi o.1))
  (nf_inj : nf.Injective)
  (bal : ∀ j, Vv (j, 0) * Vv (j, 1) = (out (j, 0)).Vv * (out (j, 1)).Vv * f.g ^ net j)

variable {f G R} {nT : ℕ}
/-- The integer pool, which starts at 0 and loses net at every slot. -/
def Ledger.pool (w : Ledger f G R nT) : ℤ := -∑ j, w.net j

/-- The claims of the supply game: openings of records, with distinct and unused nullifiers. -/
structure Claims (w : Ledger f G R nT) (I : Type*) where
  (o : I → Fin nT × Fin 2) (p : I → Kˣ) (z : I → S × Ak × Kx) (v : I → ℕ)
  (pos : ∀ c, w.pos (o c) = some (p c)) (v_lt : ∀ c, v c < 2 ^ 64 - 1)
  (opens : ∀ c, Opens f G R (w.out (o c)) (w.chi (o c).1) (z c) (f.g ^ v c))
  (distinct : Function.Injective fun c => nullifier f G (z c) (p c) (w.chi (o c).1))
  (unused : ∀ c i, w.nf i ≠ nullifier f G (z c) (p c) (w.chi (o c).1))

/-- Events 0 and 2 (its first part) are false for this ledger. -/
def Ledger.Good (w : Ledger f G R nT) : Prop :=
  ¬ G.BadA f.em R ∧ ∀ o, ¬ G.BadR f.em f.pack R (w.out o) (w.chi o.1)

theorem Ledger.Good.opens {w : Ledger f G R nT} (h : w.Good) {o z Vv} (e : Opens f G R (w.out o) (w.chi o.1) z Vv) :
    Vv = f.g ^ w.val o ∧ G.addr f.em R z = (w.out o).a := by
  have : (Vv, G.addr f.em R z) = ((w.out o).Vv, (w.out o).a) := by_contra fun n => h.2 o ⟨_, _, e, n⟩
  rw [← w.out_V]; exact Prod.mk.inj this

/-- Two openings of one record have the same keys, and so the same nullifier. -/
theorem Ledger.Good.same {w : Ledger f G R nT} (h : w.Good) {o z z' Vv Vv'} (e : Opens f G R (w.out o) (w.chi o.1) z Vv)
    (e' : Opens f G R (w.out o) (w.chi o.1) z' Vv') : G.nk z.1 = G.nk z'.1 ∧ z.2.1 = z'.2.1 :=
  (keys_eq f.em G h.1 ((h.opens e).2.trans (h.opens e').2.symm)).imp_right fun a => f.em_inj a

/-- **Theorem 2, the ledger's part**, for every program: the claims are worth at most the pool. -/
theorem supply (w : Ledger f G R nT) (h : w.Good) {I : Type*} [Fintype I] (c : Claims w I) :
    ∑ i, (c.v i : ℤ) ≤ w.pool := by
  classical
  -- the record that each input spends, if any
  have : ∀ i, ∃ r : Option (Fin nT × Fin 2), (r = none → w.Vv i = 1) ∧ ∀ o, r = some o → ∃ p, w.pos o = some p ∧
      Opens f G R (w.out o) (w.chi o.1) (w.z i) (w.Vv i) ∧ w.nf i = nullifier f G (w.z i) p (w.chi o.1) := fun i => by
    cases d : w.dummy i with
    | true => exact ⟨none, fun _ => w.dummy_V i d, by simp⟩
    | false =>
      obtain ⟨o, p, a, b, e⟩ := w.real i d
      exact ⟨some o, by simp, fun o' q => Option.some.inj q ▸ ⟨p, a, b, e⟩⟩
  choose row r0 r1 using this
  have once : ∀ i i' o, row i = some o → row i' = some o → i = i' := fun i i' o a b => by
    obtain ⟨p, a1, a2, a3⟩ := r1 i o a
    obtain ⟨p', b1, b2, b3⟩ := r1 i' o b
    obtain rfl : p = p' := Option.some.inj (a1.symm.trans b1)
    exact w.nf_inj (by rw [a3, b3, nullifier, nullifier, (h.same a2 b2).1])
  let vi : Fin nT × Fin 2 → ℕ := fun i => (row i).elim 0 w.val
  have hv : ∀ i, w.Vv i = f.g ^ vi i ∧ vi i < 2 ^ 52 := fun i => by
    cases e : row i with
    | none => simp [vi, e, r0 i e]
    | some o =>
      obtain ⟨p, -, a, -⟩ := r1 i o e
      simpa [vi, e] using And.intro (h.opens a).1 (w.val_lt o)
  have slot : ∀ j, (vi (j, 0) : ℤ) + vi (j, 1) = w.val (j, 0) + w.val (j, 1) + w.net j := fun j =>
    GateProgram.exp_balance f.g (by rw [f.order]; norm_num) _ _ _ _ _ (hv _).2 (hv _).2 (w.val_lt _) (w.val_lt _)
      (w.net_lt j) (by rw [← (hv _).1, ← (hv _).1, ← w.out_V, ← w.out_V, w.bal])
  have D := sum_congr (rfl : (univ : Finset (Fin nT)) = univ) fun j _ => slot j
  have s : ∀ u : Fin nT × Fin 2 → ℕ, ∑ j, ((u (j, 0) : ℤ) + u (j, 1)) = ∑ o, (u o : ℤ) := fun u => by
    simp [Fintype.sum_prod_type]
  rw [s, sum_add_distrib, s,
    ← sum_filter_add_sum_filter_not univ (fun o => ∀ i, row i ≠ some o) fun o => (w.val o : ℤ)] at D
  have t : ∑ i, (vi i : ℤ) = ∑ o with ¬ ∀ i, row i ≠ some o, (w.val o : ℤ) := by
    have : ∀ i, (vi i : ℤ) = ∑ o, if row i = some o then (w.val o : ℤ) else 0 := fun i => by
      cases h : row i <;> simp [vi, h]
    simp only [this]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun o _ => ?_
    split_ifs with h
    · exact sum_eq_zero fun i _ => by simp [h i]
    · simp only [not_forall, not_not] at h
      obtain ⟨i, hi⟩ := h
      rw [sum_eq_single i (fun i' _ n => by rw [if_neg fun e => n (once _ _ _ e hi)]) (by simp), if_pos hi]
  -- the claims carry the amounts of distinct unspent records
  have cv : ∀ i, c.v i = w.val (c.o i) := fun i =>
    pow_injOn_Iio_orderOf (x := f.g) (by rw [f.order]; exact c.v_lt i)
      (by rw [f.order]; exact (w.val_lt _).trans (by norm_num)) (h.opens (c.opens i)).1
  have ci : c.o.Injective := fun i i' e => c.distinct (by
    have a := c.opens i'
    have b := c.pos i'
    rw [← e] at a b
    simp only [nullifier, (h.same (c.opens i) a).1, Option.some.inj ((c.pos i).symm.trans b), e])
  have cu : ∀ i j, row j ≠ some (c.o i) := fun i j e => by
    obtain ⟨p, a1, a2, a3⟩ := r1 j _ e
    obtain rfl : p = c.p i := Option.some.inj (a1.symm.trans (c.pos i))
    exact c.unused i j (by rw [a3, nullifier, nullifier, (h.same a2 (c.opens i)).1])
  have le : ∑ i, (c.v i : ℤ) ≤ ∑ o with ∀ i, row i ≠ some o, (w.val o : ℤ) := by
    simp only [cv]
    rw [← sum_image (g := c.o) (f := fun o => (w.val o : ℤ)) fun _ _ _ _ e => ci e]
    refine sum_le_sum_of_subset_of_nonneg (fun o ho => ?_) fun _ _ _ => Nat.cast_nonneg _
    obtain ⟨i, -, rfl⟩ := mem_image.mp ho
    exact mem_filter.mpr ⟨mem_univ _, cu i⟩
  unfold Ledger.pool
  linarith

/-- The adversary wins the supply game on this ledger. -/
def Ledger.Inflated (w : Ledger f G R nT) : Prop := ∃ (n : ℕ) (c : Claims w (Fin n)), w.pool < ∑ i, (c.v i : ℤ)

/-- What is fixed before a record challenge is asked: the parameter set, the program, the matrix, the outputs of the
batch, the window of positions and the constants of the dummy items. -/
structure Before (Par S Ak Kx J1 J2 K V E N : Type*) [Field K] where
  (par : Par) (G : Prog S (S × Ak × Kx) (J1 → K) K V E N) (R : J1 ⊕ J2 → V)
  (outs : Finset (Out K V E)) (window : Finset Kˣ) (bases : Finset N)

variable {Y X Cr D Par : Type*} [DecidableEq Y]
/-- Slot j answers the record challenge d. Its answer u is valid and gives chi, and the program, the matrix and the
slot's outputs are among the data C l d. -/
def Ledger.Asked (w : Ledger f G R nT) (q : D → Y) (ok : Par → X → Prop) (chi : X → E)
    (C : List (Y × X) → D → Before Par S Ak Kx J1 J2 K V E N) (l : List (Y × X)) (j : Fin nT) (d : D) (u : X) : Prop :=
  lg l (q d) = some u ∧ ok (C l d).par u ∧ w.chi j = chi u ∧ (C l d).G = G ∧ (C l d).R = R ∧
    ∀ b, w.out (j, b) ∈ (C l d).outs

variable [Fintype Y] [Fintype X] [DecidableEq J1] [DecidableEq J2]
  [Fintype S] [Fintype Ak] [Fintype Kx] [Fintype V] [Fintype E]
  (f) (qc : Cr → Y) (hc : qc.Injective) (q3 : D → Y) (h3 : q3.Injective)
  (Gc : Cr → Prog S (S × Ak × Kx) (J1 → K) K V E N) (Rx : X → J1 ⊕ J2 → V) (hR : Reg (fun _ => True) Rx 1)
  (ok : Par → X → Prop) (chi : X → E) (ρ : Par → ℝ) (hρ : ∀ p, 0 ≤ ρ p) (r1 : ∀ p, Reg (ok p) chi (ρ p))
  (C : List (Y × X) → D → Before Par S Ak Kx J1 J2 K V E N) (hC : Stable q3 C)
  (κ : ℝ) (hκ : 0 ≤ κ) (c1 : ∀ l d, ρ (C l d).par * (C l d).outs.card ≤ κ)
  (Q : ℕ) (t : DT Y X) (hQ : t.depthLE Q)
include hc h3 hR hρ r1 hC hκ c1 hQ
/-- Events 0 and 2 over a whole run. The adversary is any decision tree of depth Q. It chooses the program through
the input c of the query for the matrix. A challenge under the parameter set p is valid with density ρ p, and κ
bounds ρ p times the number of outputs of a batch. -/
theorem good_rom :
    PrLe t (fun l => ∃ c x nT, lg l (qc c) = some x ∧ ∃ w : Ledger f (Gc c) (Rx x) nT, ¬ w.Good ∧
        ∀ j, ∃ d u, w.Asked q3 ok chi C l j d u)
      (Q * (Fintype.card S * (Fintype.card S + 1) / 2 * Fintype.card Ak / Fintype.card V)
        + Q * (κ * (2 * Fintype.card (S × Ak × Kx) / Fintype.card E))) := by
  have a := one_rom qc hc (fun _ c => Gc c) (fun _ _ _ _ => rfl) (fun _ G x => True ∧ G.BadA f.em (Rx x)) _
    (by positivity) (fun _ c => hR.push zero_le_one (bad_a_density f.em (Gc c))) Q t hQ
  have b := one_rom q3 h3 C hC (fun _ s x => ok s.par x ∧ ∃ o ∈ s.outs, s.G.BadR f.em f.pack s.R o (chi x))
    (κ * (2 * Fintype.card (S × Ak × Kx) / Fintype.card E)) (by positivity) (fun l d => ((r1 _).push (hρ _)
      (Dens.union _ _ fun o _ => bad_r_density f.em _ f.pack f.pack_inj _ o)).mono (fun _ h => h) (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (c1 l d) (by positivity))) Q t hQ
  rw [prLe_iff] at *
  refine (a.or b).mono (fun O h => ?_) (by simp)
  by_contra z
  simp only [not_or] at z
  obtain ⟨c, x, nT, e, w, bad, hw⟩ := h
  refine bad ⟨fun u => z.1 ⟨c, x, e, trivial, u⟩, fun o u => z.2 ?_⟩
  obtain ⟨d, y, a1, a2, a3, a5, a6, a7⟩ := hw o.1
  exact ⟨d, y, a1, a2, _, a7 o.2, by rw [a5, a6, ← a3]; exact u⟩

/-- **Theorem 2 for classical queries, given extraction.** Fail is the event that extraction fails. Outside it,
a win gives an inflated ledger whose matrix and record challenges are oracle answers, and whose outputs were fixed
before their challenge. -/
theorem supply_rom (Win Fail : List (Y × X) → Prop) (ep : ℝ) (hF : PrLe t Fail ep)
    (hW : ∀ l, Win l → ¬ Fail l → ∃ c x nT, lg l (qc c) = some x ∧ ∃ w : Ledger f (Gc c) (Rx x) nT, w.Inflated ∧
      ∀ j, ∃ d u, w.Asked q3 ok chi C l j d u) :
    PrLe t Win (ep + (Q * (Fintype.card S * (Fintype.card S + 1) / 2 * Fintype.card Ak / Fintype.card V)
      + Q * (κ * (2 * Fintype.card (S × Ak × Kx) / Fintype.card E)))) := by
  have a := good_rom f qc hc q3 h3 Gc Rx hR ok chi ρ hρ r1 C hC κ hκ c1 Q t hQ
  rw [prLe_iff] at *
  refine (hF.or a).mono (fun O h => or_iff_not_imp_left.mpr fun n => ?_) le_rfl
  obtain ⟨c, x, nT, e, w, ⟨m, cl, bad⟩, hw⟩ := hW _ h n
  exact ⟨c, x, nT, e, w, fun g => absurd (supply w g cl) (not_le.mpr bad), hw⟩
end GrayBox
#print axioms GrayBox.supply
#print axioms GrayBox.good_rom
#print axioms GrayBox.supply_rom
