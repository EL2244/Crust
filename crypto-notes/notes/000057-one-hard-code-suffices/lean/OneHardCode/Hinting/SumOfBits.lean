import OneHardCode.Hinting.Family

/-!
# Encrypting under a claim about a long sum (Section 13.10)

Each message of the family is sent by a ciphertext of the first tool, which delivers one of two messages according to a bit
`β y j` with a hidden index. The decryptor opens only the ciphertexts that the hidden grid selects. So it needs side information
for few of them.

Their hidden keys join the hidden key, so the outer message and table must travel inside them too. The encryptor puts these into
*all* the ciphertexts, under pads. The pad of a place is the value of a random affine function at the place's own codeword. The
family gives the labels for a garbled box, which holds the values of these functions at the rows of the grid. Those are the pads
of the selected places, and say nothing about the others. The paper masks whole ciphertexts, and needs further keys to do so.
-/

noncomputable section
namespace OneHardCode.Hinting.SumFamily
open Complexity Fintype

variable {In Row J M T U X Q F V L Labels B : Type} [AddCommGroup In] [AddCommGroup Row] [Module F2 Row] [Fintype Row]
  [DecidableEq Row] [Fintype J] [AddCommGroup M] [Module F2 M] [AddCommGroup T] [AddCommGroup U] [Fintype X] [AddCommGroup F]
  [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup L] [Module F2 L] [Finite L] [AddCommGroup Labels] [AddCommGroup B]
  [Module F2 B] {k size : ℕ} {read : (Fin k × Fin k → M) × (Fin k → Row) → Labels} {ε δ γ : ℝ}
  (family : SumFamily Row J M Labels read δ) (G : Garbling (Fin k → Row) ((Place Row k → V × (X → L)) × V) Labels B size γ)

/-! ## The decryptor and the simulator -/

/-- Open the selected ciphertexts, read the labels from their messages, and remove the pads. -/
def decrypt (read : (Fin k × Fin k → M) × (Fin k → Row) → Labels) (D : Decrypt T U X (Q → F) (M × V) L) :
    Decrypt ((Place Row k → T) × B) ((Fin k → Row) × (Fin k × Fin k → U)) ((Fin k × Fin k) × X) ((Fin k × Fin k) × Q → F) V L :=
  fun p =>
    let grid := p.2.1.1
    let inner (n : Fin k × Fin k) := D (selected p.1.1 grid n, p.2.1.2 n, fun a => p.2.2.1 (n, a), fun q => p.2.2.2 (n, q))
    let pads := G.read (p.1.2, read (fun n => (inner n).1.1, grid), grid)
    (pads.2 + ∑ n, ((inner n).1.2 + (selected pads.1 grid n).1), fun a => (inner a.1).2 a.2 + (selected pads.1 grid a.1).2 a.2)

/-- Simulated inner ciphertexts that hold only the family and the pads. -/
def padsOnly (runs : Place Row k → Run T U X (M × V) L) (a : Place Row k → M) (pad : Place Row k → AffineTable Row (V × (X → L)))
    (p : Place Row k) : T := (runs p).put ((a p, (valueAt (pad p) p.2).1), fun b => (runs p).x b • (valueAt (pad p) p.2).2 b)

/-- The simulator puts the message and the table into the box. -/
def simulate (sim : Law (Run T U X (M × V) L)) :
    Law (Run ((Place Row k → T) × B) ((Fin k → Row) × (Fin k × Fin k → U)) ((Fin k × Fin k) × X) V L) :=
  (unif (Fin k → Row)).bind fun grid => (family.sim grid).bind fun s => (sim.iid (Place Row k)).bind fun runs =>
  (unif (Fin k × Fin k → V)).bind fun share => (unif (Place Row k → AffineTable Row (V × (X → L)))).bind fun pad =>
  (G.blank grid).map fun g =>
    { u := (grid, fun n => (runs (n, grid n.1)).u)
      x := fun a => (runs (a.1, grid a.1.1)).x a.2
      put := fun m => (padsOnly runs (s g.1) pad, g.2 + G.insert
        (fun p => valueAt (pad p) (grid p.1.1) + if p.2 = grid p.1.1 then (share p.1, fun b => m.2 (p.1, b)) else 0,
          m.1 + ∑ n, share n)) }

variable {D : Decrypt T U X (Q → F) (M × V) L}

theorem simulate_valid {sim : Law (Run T U X (M × V) L)} {side : U → Q → F} (valid : ∀ r ∈ sim.support, r.Valid D (side r.u)) :
    ∀ r ∈ (family.simulate G sim).support, r.Valid (decrypt G read D) fun q => side (r.u.2 q.1) q.2 := by
  refine always_bind fun grid _ => always_bind fun s hs => always_bind fun runs mem => always_bind fun share _ =>
    always_bind fun pad _ => always_map fun g hg => ?_
  have each (p) := valid _ (Law.mem_support_pi.1 mem p)
  have labels : read (fun n => s g.1 (n, grid n.1), grid) = g.1 := (family.valid grid s hs).2 _
  refine ⟨by dsimp only; affine, fun m => ?_, fun m a active => ?_⟩ <;>
    simp only [decrypt, selected, padsOnly, (each _).message, labels, G.opens grid g hg, ite_true, Prod.fst_add, Prod.snd_add]
  · simp only [add_add_cancel_left, add_add_cancel_right]
  · rw [(each _).entries _ _ active]
    simp only [show (runs _).x _ = 1 from active, one_smul, Pi.add_apply, add_add_cancel_left]

/-- The decryptor runs the inner one only `k²` times. -/
theorem ands_decrypt [Module F2 T] [Finite T] {z n reading : ℕ} (gates : Ands D z) (reads : Ands read reading)
    (small : card Row ≤ n) : Ands (decrypt G read D)
      (k * k * (n * n * (dim (V × (X → L)) + 1)) + (size + reading) + (k * k * z + k * k * (n * n * (dim T + 1)))) := by
  let Input := ((Place Row k → T) × B) × ((Fin k → Row) × (Fin k × Fin k → U)) ×
    ((Fin k × Fin k) × X → F2) × ((Fin k × Fin k) × Q → F)
  let Opened := Fin k × Fin k → (M × V) × (X → L)
  have inner := ((ands_selected small).pre fun p : Input => (p.1.1, p.2.1.1)).share
    (.pi (f := fun p n => D (p.2 n, p.1.2.1.2 n, fun a => p.1.2.2.1 (n, a), fun q => p.1.2.2.2 (n, q))) fun n => gates.pre _)
  have pads := (reads.pre fun p : Input × Opened => (fun n => (p.2 n).1.1, p.1.2.1.1)).share
    (G.ands.pre fun p => (p.1.1.1.2, p.2, p.1.1.2.1.1))
  have select := (ands_selected small).pre fun p : (Input × Opened) × (Place Row k → V × (X → L)) × V => (p.2.1, p.1.1.2.1.1)
  have last := select.share (.affine fun p =>
    (p.1.2.2 + ∑ n, ((p.1.1.2 n).1.2 + (p.2 n).1), fun a : (Fin k × Fin k) × X => (p.1.1.2 a.1).2 a.2 + (p.2 a.1).2 a.2))
  exact (inner.share (pads.share last)).mono (by simp only [zero_add, card_prod, card_fin, le_refl])

/-! ## The encryptor

The message `f` is the sum of a function of the grid and of one `part` for each inner hidden key. -/

section
variable (f : (Fin k → Row) × (Fin k × Fin k → U) → V) (part : Fin k × Fin k → U →+ V) (Y : (Fin k × Fin k) × X → L)
  (runs : Place Row k → Run T U X (M × V) L) (share : Fin k × Fin k → V) (pad : Place Row k → AffineTable Row (V × (X → L)))

/-- The function in the box: the pads at the rows of a grid, and the last share of the message. -/
def unlock (grid : Fin k → Row) : (Place Row k → V × (X → L)) × V :=
  (fun p => valueAt (pad p) (grid p.1.1), f (grid, 0) + ∑ n, share n)

/-- Inner ciphertexts that hold the family `a` and, under the pads, a share of the message and a part of the table. -/
def filled (a : Place Row k → M) (p : Place Row k) : T :=
  (runs p).put ((a p, (valueAt (pad p) p.2).1 + (share p.1 + part p.1 (runs p).u)),
    fun b => (runs p).x b • ((valueAt (pad p) p.2).2 b + Y (p.1, b)))

/-- The whole ciphertext, if the inner ones are simulated and the family for the labels `g` has the law `messages g`. -/
def ciphertext (sim : Law (Run T U X (M × V) L)) (messages : ((Fin k → Row) → Labels) → Law (Place Row k → M)) :
    Law ((Place Row k → T) × B) :=
  (unif _).bind fun share => (unif _).bind fun pad => (G.garble (unlock f share pad)).bind fun g =>
    (messages g.1).bind fun a => (sim.iid _).map fun runs => (filled part Y runs share pad a, g.2)

variable {f} in
theorem affine_unlock (hf : Affine f) : Affine (unlock f share pad) := by
  unfold unlock valueAt
  affine

variable {runs} in
theorem affine_filled {sim : Law (Run T U X (M × V) L)} (linear : ∀ r ∈ sim.support, Affine r.put)
    (mem : runs ∈ (sim.iid (Place Row k)).support) : Affine (filled part Y runs share pad) :=
  .pi fun p => AffineIn.map (by affine) (linear _ (Law.mem_support_pi.1 mem p))

/-- A change of the pads empties all inner ciphertexts. At the rows of a grid, it shows only in the selected places. -/
theorem exists_emptying (grid : Fin k → Row) : ∃ shift,
    (∀ a pad, filled part Y runs share pad a = padsOnly runs a (pad + shift)) ∧ ∀ p, valueAt (shift p) (grid p.1.1) =
      if p.2 = grid p.1.1 then (share p.1 + part p.1 (runs p).u, fun b => (runs p).x b • Y (p.1, b)) else 0 := by
  choose shift own other using fun p : Place Row k =>
    exists_table_at p.2 (grid p.1.1) (share p.1 + part p.1 (runs p).u, fun b => (runs p).x b • Y (p.1, b))
  refine ⟨shift, fun a pad => funext fun p => ?_, other⟩
  simp only [filled, padsOnly, Pi.add_apply, valueAt_add, own, Prod.fst_add, Prod.snd_add, smul_add, smul_smul, F2.mul_self]

/-- The first tool sends any family in which each message depends on one bit. -/
theorem oblivious_ciphertext {sim : In → Law (Run T U X (M × V) L)} {β : In → J → F2}
    (twoOutcomes : ∀ j a b f Y, Affine f → Oblivious ε fun y => (sim y).map fun r => r.ideal (fun u => (a + β y j • b, f u)) Y)
    (μ : ((Fin k → Row) → Labels) → Law (Place Row k → J × M × M)) :
    Oblivious (card (Place Row k) * ε) fun y => ciphertext G f part Y (sim y) fun g => (μ g).map (pick (β y)) := by
  simp only [ciphertext, Law.map_bind]
  refine .bind _ fun share _ => .bind _ fun pad _ => .bind _ fun g _ => .bind _ fun t _ => ?_
  have each (p : Place Row k) := twoOutcomes (t p).1 (t p).2.1 (t p).2.2
    (fun u => (valueAt (pad p) p.2).1 + (share p.1 + part p.1 u)) (fun b => (valueAt (pad p) p.2).2 b + Y (p.1, b)) (by affine)
  exact ((Oblivious.pi each).map fun _ c => (c, g.2)).congr fun y => by rw [Law.pi_map]; rfl

variable {sim : Law (Run T U X (M × V) L)}

/-- The family may be replaced by one that looks the same. -/
theorem ciphertext_near (linear : ∀ r ∈ sim.support, Affine r.put) {μ ν : ((Fin k → Row) → Labels) → Law (Place Row k → M)}
    (near : ∀ g, Affine g → μ g ∼[δ] ν g) : ciphertext G f part Y sim μ ∼[δ] ciphertext G f part Y sim ν :=
  .bind _ fun share _ => .bind _ fun pad _ => .bind _ fun g hg =>
    near_process (near g.1 (G.affine_labels _ g hg)) (sim.iid _) (fun a runs => (filled part Y runs share pad a, g.2))
      fun _ mem => AffineIn.pair (affine_filled part Y share pad linear mem) (.const _)

variable {f part}

/-- **A true claim.** The family gives the labels of one grid, and so the box gives the pads of the selected places only. -/
theorem ciphertext_true (linear : ∀ r ∈ sim.support, Affine r.put) (hf : Affine f)
    (split : ∀ grid u, f (grid, u) = f (grid, 0) + ∑ n, part n (u n)) :
    (ciphertext G f part Y sim fun g => (unif _).bind fun grid => (family.sim grid).map fun s => s (g grid)) ∼[γ]
      (family.simulate G sim).map fun r => r.ideal f Y := by
  have opened := Near.bind (unif _) fun grid _ => .bind (family.sim grid) fun s hs => .bind (sim.iid _) fun runs mem =>
    .bind (unif _) fun share _ => .bind (unif _) fun pad _ =>
      (G.hides _ (affine_unlock share pad hf) grid).map (fun g => (filled part Y runs share pad (s g.1), g.2))
        ((((AffineIn.refl _).fst.map (family.valid grid s hs).1).map (affine_filled part Y share pad linear mem)).pair
          (AffineIn.refl _).snd)
  refine opened.congr (by unfold ciphertext; rearrange) ?_
  simp only [simulate, Law.bind_map, Law.map_map]
  refine Law.bind_congr _ fun grid => Law.bind_congr _ fun s => Law.bind_congr _ fun runs =>
    Eq.trans (Law.bind_congr _ fun share => ?_) (bind_shift (fun n => part n (runs (n, grid n.1)).u) _)
  obtain ⟨shift, emptied, moved⟩ := exists_emptying part Y runs share grid
  refine Eq.trans (Law.bind_congr _ fun pad => ?_) (bind_shift shift _)
  refine Law.map_congr _ fun g => Prod.ext (emptied _ _) (congrArg (g.2 + G.insert ·) (Prod.ext (funext fun ⟨n, row⟩ => ?_) ?_))
  · by_cases same : row = grid n.1 <;>
      simp only [unlock, Pi.add_apply, valueAt_add, moved, same, ite_true, ite_false, add_add_cancel_right]
  · simp only [unlock, Pi.add_apply, Finset.sum_add_distrib, split grid fun n => (runs (n, grid n.1)).u]
    cancel_pairs

/-- A ciphertext of dummies and pads alone. -/
def empty (sim : Law (Run T U X (M × V) L)) (box : Law B) : Law ((Place Row k → T) × B) :=
  family.dummy.bind fun a => (sim.iid _).bind fun runs => (unif _).bind fun pad => box.map fun b => (padsOnly runs a pad, b)

/-- **A false claim.** The family gives no labels, so the box stays closed and the pads hide everything. -/
theorem ciphertext_false {box : Law B} (closed : ∀ f, Affine f → (G.garble f).map Prod.snd ∼[ε] box) (hf : Affine f) :
    (ciphertext G f part Y sim fun _ => family.dummy) ∼[ε] family.empty sim box := by
  have hidden := Near.bind family.dummy fun a _ => .bind (sim.iid _) fun runs _ => .bind (unif _) fun share _ =>
    .bind (unif _) fun pad _ => (closed _ (affine_unlock share pad hf)).map fun b => (filled part Y runs share pad a, b)
  refine hidden.congr (by unfold ciphertext; rearrange) ?_
  refine Law.bind_congr _ fun a => Law.bind_congr _ fun runs => (Law.bind_congr _ fun share => ?_).trans (Law.bind_const _ _)
  obtain ⟨shift, emptied, -⟩ := exists_emptying part Y runs share 0
  simp only [emptied]
  exact bind_shift shift fun pad => box.map fun b => (padsOnly runs a pad, b)

end

/-- **The second tool** (the main part of Lemma 13.14, which `Setting.sumsAreCheap` completes). Ciphertexts with two outcomes for
each of the bits `β y j` give a conditional encryption for their sum. -/
theorem encryptsIf [Nontrivial (Fin k → Row)] {sim : In → Law (Run T U X (M × V) L)} {β : In → J → F2}
    (linear : ∀ y, ∀ r ∈ (sim y).support, Affine r.put)
    (twoOutcomes : ∀ j a b f Y, Affine f → Oblivious ε fun y => (sim y).map fun r => r.ideal (fun u => (a + β y j • b, f u)) Y) :
    ∃ dummy, EncryptsIf (card (Place Row k) * ε + (δ + (γ + γ + γ))) (fun y => ∑ j, β y j)
      (fun y => family.simulate G (sim y)) dummy := by
  obtain ⟨box, closed⟩ := G.box_hides
  refine ⟨fun y => family.empty (sim y) box, fun e f Y hf => ?_⟩
  obtain ⟨part, split⟩ : ∃ part : Fin k × Fin k → U →+ V, ∀ grid u, f (grid, u) = f (grid, 0) + ∑ n, part n (u n) :=
    (exists_parts (f := fun u => f (0, u)) (by affine)).imp fun _ h grid u => by rw [affine_split hf, h u, add_add_cancel_middle]
  have : Nonempty (Law (Place Row k → J × M × M)) := ⟨(family.encrypt 0 _ (.const 0)).choose⟩
  choose! μ near using family.encrypt e
  refine (oblivious_ciphertext G f part Y twoOutcomes μ).near fun y =>
    (ciphertext_near G f part Y (linear y) fun g hg => near g hg (β y)).trans ?_
  split_ifs
  · exact (family.ciphertext_true G Y (linear y) hf split).mono (by linarith [(G.hides _ (.const 0) 0).nonneg])
  · exact family.ciphertext_false G Y closed hf

end OneHardCode.Hinting.SumFamily
