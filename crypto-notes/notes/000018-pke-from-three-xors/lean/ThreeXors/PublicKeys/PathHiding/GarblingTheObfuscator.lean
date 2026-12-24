import ThreeXors.Background.Garbling.LocalityOfGarbling
import ThreeXors.PublicKeys.PathHiding.PuncturableKeyTree

/-! # The outer garbling

The circuit of the obfuscator is garbled as in Construction 12.39. All coins come from trees of keys, so that one
garbled gate (`Generators.piece`) is computed from a short seed and the wiring of that gate, in time polynomial in the
length of an address.

Together the pieces evaluate to the output of the circuit (`unpack_piece`), and they can be simulated from that output
(`piece_indist`). The circuit is a programmable circuit (a `Net`, Definition 12.37) whose hidden inputs are the data of
a node and the coins of the obfuscator. Its two public inputs are fixed to 0. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.Path.Pass

open Garble

variable {n w s s' c : ℕ} {ε : ℝ} {D O : Type}

/-- The binary form of a predecessor of a gate or of an entry of its table: a flag, a bit and an address. -/
abbrev Name (w : ℕ) : Type := F2 × F2 × V w

/-- The wiring of a gate: whether it is an output, its two predecessors, and its table. -/
abbrev Wiring (w : ℕ) : Type := F2 × (Name w × Name w) × (F2 → F2 → Name w)

/-- A garbled gate: its permute bit if it is an output, and its four rows. -/
abbrev Piece (n : ℕ) : Type := F2 × (F2 → F2 → Label n)

/-- A name read as a predecessor of a gate: either one of the two public inputs or a gate. -/
def Name.node (a : Name w) : F2 ⊕ V w := if a.1 = 0 then .inl a.2.1 else .inr a.2.2
/-- A name read as a table entry: either a constant or a hidden input. -/
def Name.entry (a : Name w) : F2 ⊕ F2 × V w := if a.1 = 0 then .inl a.2.1 else .inr a.2

open Classical in
/-- The wiring of the gate `j` of the circuit `N`. -/
noncomputable def wiring (N : Net (F2 × V w) F2 (V w) O) (j : V w) : Wiring w :=
  let name : F2 ⊕ V w → Name w := Sum.elim (0, ·, 0) (1, 0, ·)
  (if ∃ q, N.out q = j then 1 else 0, (name (N.left j), name (N.right j)),
    fun a b => (N.table j a b).elim (0, ·, 0) (1, ·))

/-- The hidden inputs of the circuit. Their first half holds the bits of the data `x` at the addresses `place`, and
their second half holds the coins `ρ`. -/
noncomputable def source [Bits D] (place : Idx D → V w) (x : D) (ρ : V w → F2) (r : F2 × V w) : F2 :=
  if r.1 = 0 then ∑ i, if place i = r.2 then bit i x else 0 else ρ r.2

/-- Every hidden input is either a coin or a sum of data bits. -/
private theorem localCirc_source [Bits D] (place : Idx D → V w) :
    LocalCirc (fun p : D × (V w → F2) => source place p.1 p.2) (len D) := by
  refine .pi fun r => localCirc_F2.2 ?_
  unfold source
  split_ifs
  · simpa [card_idx] using HasCirc.sum Finset.univ fun i _ => IsProj.hasCirc (s := 0)
      (f := fun p : D × (V w → F2) => if place i = r.2 then bit i p.1 else 0) (by fun_prop)
  · exact IsProj.hasCirc (by fun_prop)

/-- Splits a garbling into one piece per gate. -/
private noncomputable def pieces (N : Net (F2 × V w) F2 (V w) O) (Z : Garbled n (V w) O) (j : V w) : Piece n :=
  (Function.extend N.out Z.2 0 j, fun α β => Z.1 (j, α, β))

private theorem isProj_pieces [Finite O] (N : Net (F2 × V w) F2 (V w) O) : IsProj (pieces (n := n) N) := by
  unfold pieces
  fun_prop

/-- The generators of the outer garbling. Each long string is made from the leaves of a tree of keys. -/
structure Generators (n : ℕ) : Type where
  /-- Expands a key of a tree into the keys of its two children. -/
  double : V n → F2 → V n
  /-- Turns a leaf into one label of a pad. -/
  label : V n → Label n
  /-- Turns a leaf into the permute bit and the two keys of a gate. -/
  gate : V n → F2 × (F2 → V n)
  /-- Turns a leaf into one coin of the obfuscator. -/
  coin : V n → F2
  /-- Turns a leaf into the mask of one piece. -/
  block : V n → Piece n
  /-- Expands the seed of a node into the keys for its children, for the obfuscator's coins, for the coins of the gates
  and for the pads of the public inputs. -/
  seed : V n → Kids n × V n × V n × (F2 → F2 → V n)

namespace Generators
variable (G : Generators n)

/-- The long one-time pad that a key expands to. Each of its labels comes from one leaf of a tree. -/
def pads (k : V n) : Pads n (V w) := fun q =>
  (Program.mk G.double G.label).value k (Fin.cons q.2 (Fin.cons q.1.2.1 (Fin.cons q.1.2.2 q.1.1)) : V (w + 3))

/-- The permute bit and the two keys of each gate, derived from one key. -/
def gates (k : V n) : Coins n (V w) := (Program.mk G.double G.gate).value k

/-- The coins of the obfuscator, derived from one key. -/
def coins (k : V n) : V w → F2 := (Program.mk G.double G.coin).value k

/-- One mask for each piece, derived from one key. -/
def mask (k : V n) : V w → Piece n := (Program.mk G.double G.block).value k

/-- The garbled gate at the address `j` with the wiring `m`. All coins come from the seed `σ`, and the data of the node
are `x` applied to the keys for its children. -/
noncomputable def piece [Bits D] (place : Idx D → V w) (x : Kids n → D) (σ : V n) (j : V w) (m : Wiring w) : Piece n :=
  let z := G.seed σ
  (m.1 * (G.gates z.2.2.1 j).1, fun α β =>
    row G.pads (G.gates z.2.2.1) (fun i v q => if v = 0 then 0 else G.pads (z.2.2.2 i v) q) m.2.1.1.node m.2.1.2.node
      (fun a b => (m.2.2 a b).entry.elim id (source place (x z.1) (G.coins z.2.1))) (j, α, β))

variable (N : Net (F2 × V w) F2 (V w) O)

/-- Assembles the garbling from its pieces and evaluates it. -/
def unpack (W : V w → Piece n) : O → F2 :=
  evaluate G.pads N 0 0 (fun ρ => (W ρ.1).2 ρ.2.1 ρ.2.2, fun q => (W (N.out q)).1)

/-- The outer garbling, simulated from its output `z` with the coins `ξ`. -/
noncomputable def sim [Fintype O] (ξ : (V w → Label n) × (Row (V w) → Label n)) (z : O → F2) (j : V w) : Piece n :=
  let Z := simulate G.pads N 0 0 ξ.1 ξ.2 z
  (∑ q, if N.out q = j then Z.2 q else 0, fun α β => Z.1 (j, α, β))

/-- Every generator is pseudorandom. -/
structure Secure (s : ℕ) (ε : ℝ) : Prop where
  double : Pseudorandom s ε G.double
  label : Pseudorandom s ε G.label
  gate : Pseudorandom s ε G.gate
  coin : Pseudorandom s ε G.coin
  block : Pseudorandom s ε G.block
  seed : Pseudorandom s ε G.seed

/-- The generators of the trees have circuits of size `c`. -/
structure Small (c : ℕ) : Prop where
  double : HasCirc G.double c
  label : HasCirc G.label c
  gate : HasCirc G.gate c
  coin : HasCirc G.coin c
  block : HasCirc G.block c
  lens : n + 1 ≤ c

/-- The garbling as a function of the children's keys, the obfuscator's coins, the gates' coins and the pads
of the public inputs. -/
private noncomputable def garbling [Bits D] (place : Idx D → V w) (x : Kids n → D)
    (p : Kids n × (V w → F2) × Coins n (V w) × (F2 → F2 → Pads n (V w))) : Garbled n (V w) O :=
  garble G.pads N p.2.2.1 (source place (x p.1) p.2.1) fun i v => if v = 0 then 0 else p.2.2.2 i v

/-- Expands the keys in a seed into all the coins of the garbling. -/
private def expand (z : Kids n × V n × V n × (F2 → F2 → V n)) :
    Kids n × (V w → F2) × Coins n (V w) × (F2 → F2 → Pads n (V w)) :=
  (z.1, G.coins z.2.1, G.gates z.2.2.1, fun i v => G.pads (z.2.2.2 i v))

/-- The gates that are garbled one by one, each from its wiring, form a garbling of the whole circuit. -/
private theorem piece_wiring [Bits D] (inj : Function.Injective N.out) (place : Idx D → V w) (x : Kids n → D)
    (σ : V n) : (fun j => G.piece place x σ j (wiring N j)) =
      pieces N (G.garbling N place x (G.expand (G.seed σ))) := by
  have node (v : F2 ⊕ V w) : Name.node (v.elim (0, ·, 0) (1, 0, ·)) = v := by cases v <;> rfl
  have entry (v : F2 ⊕ F2 × V w) : Name.entry (v.elim (0, ·, 0) (1, ·)) = v := by cases v <;> rfl
  refine funext fun j => Prod.ext ?_ ?_
  · simp only [piece, wiring, pieces]
    split_ifs with out
    · obtain ⟨q, rfl⟩ := out
      rw [one_mul, inj.extend_apply]
      rfl
    · rw [zero_mul, Function.extend_apply' _ _ _ out]
      rfl
  · simp only [piece, wiring, node, entry, pieces, garbling, expand, garble]
    congr! 5 with α β i v
    split_ifs <;> rfl

variable {G}

/-- Each bit of a long pad has a small circuit. -/
private theorem localCirc_pads (small : G.Small c) : LocalCirc (G.pads (w := w)) ((w + 4) * c) :=
  .pi fun _ => (Program.hasCirc_value (P := ⟨G.double, G.label⟩) small.double small.label _).localCirc

/-- A long pad is pseudorandom. -/
private theorem pseudorandom_pads (secure : G.Secure s ε) (small : G.Small c)
    (le : s' + (2 * s' + 1) * ((w + 4) * c) ≤ s) : Pseudorandom s' (8 * 2 ^ w * (w + 4) * ε) (G.pads (w := w)) := by
  refine ((Program.pseudorandom_value (P := ⟨G.double, G.label⟩) (h := w + 3) secure.double secure.label small.double
    small.label le).restrict fun q q' eq => ?_).mono le_rfl (le_of_eq (by push_cast; ring))
  simp only [Fin.cons_inj] at eq
  exact Prod.ext (Prod.ext eq.2.2.2 (Prod.ext eq.2.1 eq.2.2.1)) eq.1

/-- All the coins that a seed expands to are jointly pseudorandom. -/
private theorem pseudorandom_expand (secure : G.Secure s ε) (small : G.Small c)
    (le : s' + (2 * s' + 1) * ((w + 4) * c) ≤ s) :
    Pseudorandom s' (35 * 2 ^ w * (w + 4) * ε) fun σ => G.expand (w := w) (G.seed σ) := by
  have short : (w + 1) * c ≤ (w + 4) * c := by gcongr; omega
  have le' : s' + (2 * s' + 1) * ((w + 1) * c) ≤ s := le_trans (by gcongr) le
  -- Each key expands to a pseudorandom string, so independent keys expand to a pseudorandom tuple.
  have coins := Program.pseudorandom_value (P := ⟨_, _⟩) secure.double secure.coin small.double small.coin le'
  have gates := Program.pseudorandom_value (P := ⟨_, _⟩) secure.double secure.gate small.double small.gate le'
  have pads := Pseudorandom.pi fun _ : F2 => Pseudorandom.pi fun _ : F2 => pseudorandom_pads secure small le
  have keys := (Pseudorandom.id (α := Kids n)).pair fun _ =>
    coins.pair fun _ => gates.pair fun _ => pads
  -- Each bit of the expansion has a small circuit, so the keys may themselves be pseudorandom.
  have circ : LocalCirc (G.expand (w := w)) ((w + 4) * c) := by
    refine (IsProj.localCirc (by fun_prop)).prodMk (.prodMk (.pi fun j => ?_) (.prodMk (.pi fun j => ?_)
      (.pi fun i => .pi fun v => (localCirc_pads small).comp_proj (by fun_prop))))
    · exact (((Program.hasCirc_value (P := ⟨G.double, G.coin⟩) small.double small.coin j).mono short).comp_proj
        (by fun_prop)).localCirc
    · exact (((Program.hasCirc_value (P := ⟨G.double, G.gate⟩) small.double small.gate j).mono short).comp_proj
        (by fun_prop)).localCirc
  refine (secure.seed.derive keys circ le).mono le_rfl ?_
  have pos : 0 ≤ ε := secure.seed.nonneg
  have one : (1 : ℝ) ≤ 2 ^ w := one_le_pow₀ one_le_two
  have : 0 ≤ (2 ^ w - 1) * ε := by positivity
  have : 0 ≤ 2 ^ w * w * ε := by positivity
  simp only [ZMod.card, Nat.cast_ofNat]
  nlinarith

variable {N} {f : (F2 × V w → F2) → (F2 → F2) → O → F2} (h : N.Computes f)
include h

/-- **Correctness.** The pieces evaluate to the output of the circuit on the data and the coins that the seed
determines. -/
theorem unpack_piece [Bits D] (place : Idx D → V w) (x : Kids n → D) (σ : V n) :
    G.unpack N (fun j => G.piece place x σ j (wiring N j)) =
      f (source place (x (G.seed σ).1) (G.coins (G.seed σ).2.1)) 0 := by
  rw [G.piece_wiring N h.injective]
  simp only [unpack, pieces, h.injective.extend_apply]
  exact evaluate_garble G.pads 0 h (G.gates (G.seed σ).2.2.1) _ fun i v =>
    if v = 0 then 0 else G.pads ((G.seed σ).2.2.2 i v)

/-- The simulation is that of Construction 12.39, split into pieces. -/
private theorem sim_eq [Fintype O] (ξ : (V w → Label n) × (Row (V w) → Label n)) (z : O → F2) :
    G.sim N ξ z = pieces N (simulate G.pads N 0 0 ξ.1 ξ.2 z) := by
  refine funext fun j => Prod.ext ?_ rfl
  by_cases out : ∃ q, N.out q = j
  · obtain ⟨q, rfl⟩ := out
    simp only [sim, pieces, h.injective.extend_apply]
    exact (Finset.sum_eq_single q (fun _ _ ne => ite_eq_right (h.injective.ne ne)) (by simp)).trans (ite_eq_left rfl)
  · simp [sim, pieces, not_exists.1 out]

/-- For fixed coins, the simulation takes one gate for each output bit. -/
theorem hasCirc_sim [Fintype O] (ξ : (V w → Label n) × (Row (V w) → Label n)) : HasCirc (G.sim N ξ) (2 ^ w) := by
  have card : Fintype.card O ≤ 2 ^ w := by simpa using Fintype.card_le_of_injective _ h.injective
  have masks : IsShift fun (z : O → F2) q => (ξ.1 (N.out q)).1 + z q := by fun_prop
  exact ((isProj_pieces N).comp_circ (((IsProj.const _).hasCirc (s := 0)).prodMk masks.hasCirc)).congr (sim_eq h ξ)
    |>.mono (by simpa using card)

/-- **Security.** For a uniform seed, the pieces are indistinguishable from a simulation that is given only the output
of the circuit on uniform keys and coins. The number `t` bounds the length of the data and the circuit that computes
them from the keys. -/
theorem piece_indist [Bits D] [Fintype O] (secure : G.Secure s ε) (small : G.Small c) (place : Idx D → V w)
    {x : Kids n → D} {t : ℕ} (circ : HasCirc x t) (short : len D ≤ t)
    (le : 1000 * (s' + 1) * 4 ^ w * (w + c + t + 1) ^ 3 ≤ s) :
    (law fun σ j => G.piece place x σ j (wiring N j)) ≈[s', 100 * 4 ^ w * (w + 4) * ε]
      law fun q : (Kids n × (V w → F2)) × _ => G.sim N q.2 (f (source place (x q.1.1) q.1.2) 0) := by
  -- Each bit of the garbling is computed from the expanded coins by a circuit of size `T`.
  let T := 4 * (t + t) + 8 * ((w + 4) * c) + 58
  have hidden : LocalCirc (fun p : Kids n × (V w → F2) × Coins n (V w) × (F2 → F2 → Pads n (V w)) =>
      source place (x p.1) p.2.1) (t + t) :=
    ((localCirc_source place).mono short).comp_circ
      ((circ.comp_proj (by fun_prop)).prodMk (IsProj.hasCirc (s := 0) (by fun_prop)))
  have view : LocalCirc (G.garbling N place x) T :=
    localCirc_garble (localCirc_pads small) N (by fun_prop) hidden (by fun_prop)
  -- A reduction computes only the bits that the distinguisher reads, which `s` allows for.
  have size : s' + (2 * s' + 1) * T + (2 * (s' + (2 * s' + 1) * T) + 1) * ((w + 4) * c) ≤ s := by
    have lens := small.lens
    have two : w + 1 ≤ 2 ^ w := w.lt_two_pow_self
    rw [show 4 ^ w = 2 ^ w * 2 ^ w from mul_pow 2 2 w] at le
    generalize 2 ^ w = p at two le
    generalize hm : w + c + t + 1 = m at le
    have tree : (w + 4) * c ≤ 4 * (p * m) := by
      rw [← mul_assoc]
      gcongr <;> omega
    have : m ≤ p * m := Nat.le_mul_of_pos_left _ (by omega)
    have bound : (2 * s' + 1) * ((2 * T + 1) * (2 * ((w + 4) * c) + 1)) ≤
        (2 * (s' + 1)) * ((139 * (p * m)) * (9 * (p * m))) := by
      gcongr <;> omega
    have : (s' + 1) * (p * m) ^ 2 * 2 ≤ (s' + 1) * (p * m) ^ 2 * m := by gcongr; omega
    nlinarith
  -- First replace the expanded coins by uniform ones.
  have real := (pseudorandom_expand secure small size).coins view le_rfl
  -- Then simulate the garbling, by Lemma 12.40(b).
  have pads := pseudorandom_pads (s' := s') secure small (le_trans (by gcongr <;> omega) size)
  have ideal : law (G.garbling N place x) ≈[s', Fintype.card (V w) * (8 * 2 ^ w * (w + 4) * ε)]
      law fun q : (Kids n × (V w → F2)) × (V w → Label n) × (Row (V w) → Label n) =>
        simulate G.pads N 0 0 q.2.1 q.2.2 (f (source place (x q.1.1) q.1.2) 0) := by
    rw [← law_equiv (Equiv.prodAssoc ..)]
    refine Indist.law_prod fun ξ => ?_
    simpa only [Pi.zero_apply, garbling, Equiv.prodAssoc_apply] using
      garble_indist 0 0 h pads (source place (x ξ.1) ξ.2)
  -- Split both sides into pieces, and add the two advantages.
  rw [law_congr (G.piece_wiring N h.injective place x), law_congr fun q => sim_eq h _ _]
  refine ((real.trans ideal).map_proj (isProj_pieces N)).mono le_rfl ?_
  have pos : 0 ≤ ε := secure.seed.nonneg
  have one : (1 : ℝ) ≤ 2 ^ w := one_le_pow₀ one_le_two
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (4 : ℝ) ^ w = 2 ^ w * 2 ^ w by rw [← mul_pow]; norm_num]
  have : 0 ≤ (2 ^ w - 1) * (2 ^ w * ((w + 4) * ε)) := by positivity
  have : 0 ≤ 2 ^ w * (2 ^ w * ((w + 4) * ε)) := by positivity
  linarith

omit h in
/-- The masks of all pieces are jointly pseudorandom. -/
theorem pseudorandom_mask (secure : G.Secure s ε) (small : G.Small c) (le : s' + (2 * s' + 1) * ((w + 1) * c) ≤ s) :
    Pseudorandom s' (2 ^ w * (w + 1) * ε) (G.mask (w := w)) :=
  (Program.pseudorandom_value (P := ⟨G.double, G.block⟩) secure.double secure.block small.double small.block le).mono
    le_rfl (by rw [mul_assoc, add_one_mul])

end Generators

end Pke.Path.Pass
