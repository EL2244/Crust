import MaskedHiding.LeafChainInstance
import MaskedHiding.LeafWordsSent
import MaskedHiding.ProverRandomness
import Reproof.Parameters
/-! Closed instances at both shapes of the wallet proof: passing challenges, and salts from a tree. -/
open Finset Classical
set_option exponentiation.threshold 1000
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding LeafRounds

/-- the chain opens what the protocol opens -/
theorem opened_chain {W Ω Msg Val Co Nn Sn Sn' St A V Sp : Type} {Nd : ℕ → Type} [AddCommGroup A] [AddCommGroup V] [Fintype (Nd 0)]
    (c : Chunk Val Co Nn Sn St Sp) (I : Iop W Ω Msg Co Nn Sn' St (Nd 0) A V) (u ω cs) :
    (c.iop I).opened (((c.iop I).P u).view ω cs) = I.opened ((I.P u).view ω.2 (c.coins cs)) := by
  rw [Prover.view, Prover.view, ← c.keep_fed _ ω.1]; rfl

/-- the two shapes (a, k, ϱ) -/
def walletShape (two : Bool) : ℕ × ℕ × ℕ := if two then (36, 1392, 187) else (39, 1296, 177)
theorem walletShape_mem (two) : walletShape two = (39, 1296, 177) ∨ walletShape two = (36, 1392, 187) := by
  cases two; exacts [.inl rfl, .inr rfl]

section
variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra F L]
  [Algebra (ZMod 2) K] [Finite F] [Finite L] [Finite K] [IsScalarTower (ZMod 2) F K] {P : Prog F K}

/-- passing answers of every length exist -/
theorem passing_prefix {Val Co M T Nn Sn St J Sp V : Type} [AddCommGroup V] [Fintype Nn] [Finite Val] [Nonempty Val]
    {Z : Sched P L J Co M T Nn Sn St V} {c : Chunk Val Co Nn Sn St Sp} (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128)
    (r : Reads Z c) (x) : ∀ k, ∃ cs, cs.length = k ∧ (Z.iop x).InP cs
  | 0 => ⟨[], rfl, trivial⟩
  | 1 => ⟨[Z.y0.1], rfl, trivial, ⟨r.first.1 _, fun _ e => (by cases e), fun _ => r.xt _ _⟩, trivial⟩
  | i + 2 => by
    obtain ⟨cs, l, p⟩ := passing_prefix hF hK r x (i + 1)
    have q := Z.passing x cs p
    rw [l, Nat.add_sub_cancel] at q
    obtain ⟨h, e, q⟩ := P.extend hF hK q 1
    obtain ⟨gb, a, b⟩ := r.ans i
    obtain ⟨y, hy⟩ : ∃ y, (gb (c.dec y), Z.co (c.dec y)) = (fun _ => false, h i) := by
      by_contra n
      have := congrArg (fun μ => μ.w (fun _ => false, h i)) a
      simp only [w_map, w_unif] at this
      rw [Pr_false _ (not_exists.mp n), eq_comm, inv_eq_zero, Nat.cast_eq_zero] at this
      exact Nat.card_pos.ne' this
    refine ⟨c.dec y :: cs, by simp [l], p, ⟨l ▸ (b _).mpr (congrArg Prod.fst hy), fun j k => ?_, fun _ => r.xt _ _⟩, trivial⟩
    obtain rfl : j = i := by omega
    rw [show Z.co (c.dec y) = h j from congrArg Prod.snd hy]
    exact P.Ok_congr e _ (q j (by omega))

/-- the last message opens the columns at the points, and no earlier message opens any -/
theorem opened_eq {Val M T Sn St V Nn : Type} {Nd : ℕ → Type} [AddCommGroup V] [Fintype T] [Fintype (Nd 0)]
    (Z : Sched P L (Nd 0) Val M T Nn Sn St V) (x u ω cs) :
    (Z.iop x).opened (((Z.iop x).P u).view ω cs) = if Z.n ≤ cs.length then univ.map (Z.pts (pre cs Z.tp)) else ∅ := by
  have := Z.htp
  ext j
  simp only [Iop.opened, mem_filter, mem_univ, true_and, Sched.iop, Sched.prover, Prover.view, List.head?_cons, Option.bind_some, Sched.out]
  by_cases l : Z.n ≤ cs.length
  · rw [if_neg (by rintro rfl; simp at l; omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos l]
    simp only [Sum.elim_inr, mem_map, mem_univ, true_and]
    by_cases e : ∃ t, Z.pts (pre cs Z.tp) t = j
    · obtain ⟨t, rfl⟩ := e
      rw [(Z.pts _).injective.extend_apply]; simp
    · rw [Function.extend_apply' _ _ _ e]; simpa using e
  · rw [if_neg l]; split_ifs <;> first | omega | simp
end

/-- At both shapes, for the one-gate circuit of `leaf_built`, the hypotheses of the statements on the wallet proof hold together,
with one call a message and any column hash: two valid tables, passing challenges, and passing answers of every length. -/
theorem wallet_premises (two : Bool) :
    ∃ (F L K : Type) (_ : Field F) (_ : Field L) (_ : Field K) (_ : Algebra (ZMod 2) F) (_ : Algebra F K)
      (_ : Algebra F L) (_ : Algebra (ZMod 2) K) (_ : Finite F) (_ : Finite L) (_ : Finite K)
      (_ : IsScalarTower (ZMod 2) F K) (P : Prog F K),
      let Co := (Fin 7 → Bool) × Ans K
      let St := Fin 256 → Bool
      ∀ col, ∃ (m t : ℕ) (Z : Sched P L (Fin 25 × Fin 2048) Co Unit (Fin 25) (Fin (2 ^ 32)) (Fin m) St (Fin 5 → K))
        (c : Chunk (Co × St) Co (Fin (2 ^ 32)) (Fin m) St K)
        (Hs : (Empty → Co × St) → (Fin 8 → K) → Hsh _ (Co × St) (Fin (2 ^ 32)) St ((Fin 8 → K) ⊕ K × K × K) _ _ _ St _)
        (cut : _ → (Fin t → Co × St) → _),
        (P.na, P.k, P.ϱ) = walletShape two ∧ P.k ≤ 2080 ∧ (∃ x, TwoWitnesses P x) ∧ (c.n = Z.n ∧ c.sp = unif K) ∧ (∀ H0 x, (Hs H0 x).h = col ∧ (Hs H0 x).out = id) ∧
        Reads Z c ∧ LeafC (fun _ => P) id (fun _ _ => Z) (fun _ _ => c) Hs 51200 ∧
        (∃ h, P.Passing (P.q + 24) h ∧ CoinsGood P h) ∧ (∀ x k, ∃ cs, cs.length = k ∧ (Z.iop x).InP cs) ∧
        ∀ H0 : Empty → Co × St, let I := leafC (fun _ => P) id (fun _ _ => Z) (fun _ _ => c) H0
          Cut I cut ∧ ∀ x, (I x).HypWI (1 / 2 ^ 640) := by
  obtain ⟨F, L, K, _, _, _, _, _, _, _, _, _, _, _, P, e, v, k⟩ := leaf_chain_instance _ (walletShape_mem two)
  refine ⟨F, L, K, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, P, ?_⟩
  intro Co St col
  obtain ⟨m, t, Z, c, Hs, cut, _, n, ⟨sp, -⟩, r, -, o, h, i⟩ := k (fun _ => 1) (fun _ => one_pos) rfl (P0 := Empty) (M := Unit) (Pf := Unit) 0
    (fun _ _ => 0) (fun _ _ => ()) (fun _ _ _ _ => ()) (fun _ _ => col) fun _ x _ _ _ _ => .inl x
  refine ⟨m, t, Z, c, Hs, cut, e, ?_, v, ⟨by simpa using n, sp⟩, fun a x => ⟨(o a x).1, (o a x).2.1⟩, r, h,
    (passing_fed h.hF h.hK).2.imp fun _ p => ⟨p, (passing_fed h.hF h.hK).1 _ p⟩, passing_prefix h.hF h.hK r,
    fun H0 => ⟨(i H0).1, fun x => (leaf_chain_premises h H0 x).2.1⟩⟩
  have := congrArg (·.2.1) e
  cases two <;> simp [walletShape] at this <;> omega

/-- nodes k levels below the 50 roots, in trees of arity 4 -/
abbrev Below : ℕ → Type
  | 0 => Fin 50
  | k + 1 => Below k × Option (Fin 3)
/-- nodes of 50 trees of arity 4 and height 5 over the 51,200 columns -/
def WalletNodes : ℕ → Type
  | 0 => Fin 25 × Fin 2048
  | 1 => Below 4
  | 2 => Below 3
  | 3 => Below 2
  | 4 => Below 1
  | _ + 5 => Below 0
instance : Fintype (WalletNodes 0) := inferInstanceAs (Fintype (Fin 25 × Fin 2048))
theorem card_below : ∀ k, Nat.card (Below k) = 50 * 4 ^ k
  | 0 => Nat.card_fin 50
  | k + 1 => by rw [Below, Nat.card_prod, card_below k, pow_succ, mul_assoc]; simp
theorem card_nodes : ∀ i, Nat.card (WalletNodes i) = 50 * 4 ^ (5 - i)
  | 0 => by simp [WalletNodes]
  | 1 => card_below 4
  | 2 => card_below 3
  | 3 => card_below 2
  | 4 => card_below 1
  | i + 5 => by rw [Nat.sub_eq_zero_of_le (Nat.le_add_left 5 i)]; exact card_below 0
instance (i) : Finite (WalletNodes i) := Nat.finite_of_card_ne_zero (by rw [card_nodes]; positivity)

/-- a generator for 25 openings with labels of seven words, for any node and root hashes -/
theorem wallet_forest {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2 ^ 128) (node) (root : (Fin 50 → Digest) → Digest) :
    ∃ G : Forest WalletNodes (Fin 3) (Fin 7 → K) (Fin 5 → K) Digest, G.i₀ = 5 ∧ G.node = node ∧ HEq G.root root ∧ G.OK 25 := by
  have c : ∀ i, Nat.card (WalletNodes i) ≤ Nat.card K := fun i => by
    rw [hK, card_nodes]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right four_pos (Nat.sub_le 5 i))).trans (by norm_num)
  obtain ⟨pl⟩ : Nonempty (WalletNodes 1 × Option (Fin 3) ≃ WalletNodes 0) :=
    Finite.card_eq.mp (by rw [Nat.card_prod, card_nodes, card_nodes]; simp)
  have pt : ∀ i, WalletNodes i ↪ K := fun i => by
    have := Fintype.ofFinite (WalletNodes i); have := Fintype.ofFinite K
    exact (Function.Embedding.nonempty_of_card_le (by simpa using c i)).some
  have sv : (Fin 21 → K) ≃+ (Fin 3 → Fin 7 → K) :=
    (LinearEquiv.ofFinrankEq (R := K) _ _ (by simp [Module.finrank_pi_fintype])).toAddEquiv
  exact ⟨{ i₀ := 5
           kid := fun | 0 => pl | 1 => id | 2 => id | 3 => id | 4 => id | _ + 5 => Prod.fst
           par := fun | 0 => pl.symm | 1 => id | 2 => id | 3 => id | 4 => id | _ + 5 => fun n => (n, none)
           par_kid := fun | 0, _ => pl.left_inv | 1, _ => fun _ => rfl | 2, _ => fun _ => rfl | 3, _ => fun _ => rfl | 4, _ => fun _ => rfl
           kid_par := fun | 0, _ => pl.right_inv | 1, _ => fun _ => rfl | 2, _ => fun _ => rfl | 3, _ => fun _ => rfl | 4, _ => fun _ => rfl
           leaf := fun _ _ => default, node := node, root := root
           cut := fun l i => l (i.castLE (by norm_num))
           pool := fun i => (unif (Fin 100 → Fin 7 → K)).map fun c a => ∑ j : Fin 100, pt i a ^ (j : ℕ) • c j
           key := fun _ => Reproofs.hankelKey 7 sv }, rfl, rfl, HEq.rfl,
    map_unif_surj _ (fun _ _ => rfl) fun s => ⟨fun i => if h : i.val < 5 then s ⟨i, h⟩ else 0, funext fun i => by simp⟩,
    fun _ _ => ReproofResults.hankelKey_universal _ _,
    fun i _ => by rw [Nat.card_fin]; exact ReproofResults.polynomial_pool _ (pt i).injective 100,
    by rw [Nat.card_fin]; exact (Nat.card_fin 50).le.trans (by norm_num)⟩

/-- The wallet proof for the same circuit meets all hypotheses of `wi_true_tree`, with e = e' = 51,200 / 2^384.  It has two valid
tables, every call has nonces, passing answers reach the last message, and that message opens 25 columns.  The column and node hashes are arbitrary.  The proof runs on the chain, whose messages carry the further key word.  Calls absorb one 256-bit value, any function of the statement,
the key, that word and the 50 roots, and the record shows it and the paths. -/
theorem wallet_treed (two : Bool) (node : ∀ i, WalletNodes (i + 1) → (Option (Fin 3) → Digest) → Digest) :
    ∃ (F L K : Type) (_ : Field F) (_ : Field L) (_ : Field K) (_ : Algebra (ZMod 2) F) (_ : Algebra F K)
      (_ : Algebra F L) (_ : Algebra (ZMod 2) K) (_ : Finite F) (_ : Finite L) (_ : Finite K)
      (_ : IsScalarTower (ZMod 2) F K) (P : Prog F K) (m : ℕ)
      (Z : Sched P L (WalletNodes 0) ((Fin 7 → Bool) × Ans K) Unit (Fin 25) (Fin (2 ^ 32)) (Fin m) (Fin 256 → Bool) (Fin 5 → K))
      (c : Chunk (((Fin 7 → Bool) × Ans K) × (Fin 256 → Bool)) _ (Fin (2 ^ 32)) (Fin m) (Fin 256 → Bool) K)
      (G : Forest WalletNodes (Fin 3) (Fin 7 → K) (Fin 5 → K) Digest),
      (P.na, P.k, P.ϱ) = walletShape two ∧ (∃ x, TwoWitnesses P x) ∧ Z.Built ∧ (∀ i, ∃ ν, Z.cap i ν) ∧ c.n = Z.n ∧ c.sp = unif K ∧ Reads Z c ∧ G.i₀ = 5 ∧ G.node = node ∧ G.OK 25 ∧
      (Fintype.card (WalletNodes 0) : ℝ) * (Nat.card Digest * (1 / 2 ^ 640)) ≤ 51200 / 2 ^ 384 ∧
      Nat.card (WalletNodes 0) * (Nat.card Digest ^ 2 / Nat.card (Fin 7 → K) : ℝ) ≤ 51200 / 2 ^ 384 ∧
      ∀ x, let I := c.iop (Z.iop x)
        c.Fits (Z.iop x) ∧ I.HypWI (1 / 2 ^ 640) ∧ I.salt = unif _ ∧ (∃ cs, cs.length = Z.n ∧ (Z.iop x).InP cs) ∧
        (∀ u ω cs, cs.length = c.n → (I.opened ((I.P u).view ω cs)).card = 25) ∧
        (∀ u ω cs, (((I.P u).view ω cs).getLast?.map Prod.snd) = some ω.1) ∧
        ∀ h init rt, Treed I ⟨h, init, fun T d ms o => (T, rootOf G (rt T ms.getLast?) d, ms,
            if ms.length ≤ c.n then none else some (o, sides G d (I.opened ms))),
          fun r => (r.1, rootOf G (rt r.1 r.2.2.1.getLast?) r.2.1, sides G r.2.1 (I.opened r.2.2.1), r.2.2)⟩ G rt c.n 25 := by
  obtain ⟨F, L, K, _, _, _, _, _, _, _, _, _, _, _, P, k⟩ := wallet_premises two
  obtain ⟨m, _, Z, ch, _, _, e, -, v, ⟨cn, sp⟩, -, r, c, -, p, w⟩ := k fun _ _ _ => false
  have cF := c.hF; have cK := c.hK; have b : Z.Built := c.built (·.elim) 0
  obtain ⟨G, g0, g1, -, g3⟩ := wallet_forest cK node default
  have n : Nat.card (WalletNodes 0) = 51200 := card_nodes 0
  have fit : ∀ x, ch.Fits (Z.iop x) := c.fits (·.elim)
  have op : ∀ x u ω cs, Iop.opened (Nd := WalletNodes) (ch.iop (Z.iop x)) (((ch.iop (Z.iop x)).P u).view ω cs)
      = if Z.n ≤ (ch.coins cs).length then univ.map (Z.pts (pre (ch.coins cs) Z.tp)) else ∅ := fun x u ω cs => by
    exact (opened_chain (Nd := WalletNodes) ch (Z.iop x) u ω cs).trans (opened_eq (Nd := WalletNodes) Z x u ω.2 _)
  have ln : ∀ cs : List _, ch.n ≤ cs.length → Z.n ≤ (ch.coins cs).length := fun cs l => by
    rw [ch.coins_len]; exact (fit 0).n.ge.trans (ch.cnt_mono l)
  refine ⟨F, L, K, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, P, m, Z, ch, G, e, v, b, fun i => ?_, cn, sp, r, g0, g1, g3, ?_, ?_, fun x =>
    ⟨fit x, (w (·.elim)).2 x, b.salt, p x _, fun u ω cs l => ?_, fun u ω cs => ?_,
      fun h init rt => example_treed _ G h init rt _ _ (fun u ω cs => ?_) fun u ω c cs l => ?_⟩⟩
  · cases i with
    | zero => exact r.first.2
    | succ i => exact filter_nonempty_iff.mp (card_pos.mp (by rw [r.cap, Leaf.cap]; split_ifs <;> positivity)) |>.imp fun _ a => a.2
  · rw [← Nat.card_eq_fintype_card, n, card_digest]; norm_num
  · rw [n, card_digest, Nat.card_fun, cK, Nat.card_fin]; norm_num
  · refine (congrArg card (op x u ω cs)).trans ?_
    rw [if_pos (ln _ l.ge)]; exact (card_map _).trans (card_fin 25)
  · rw [Prover.view, fed_last]; rfl
  · refine (congrArg card (op x u ω cs)).trans_le ?_
    split_ifs
    · exact ((card_map _).trans (card_fin 25)).le
    · exact Nat.zero_le _
  · have l' := ln _ l
    refine (op x u ω _).trans (Eq.trans ?_ (op x u ω cs).symm)
    rw [ch.coins_cons]
    by_cases a : ch.last cs.length
    · rw [if_pos a, if_pos l', if_pos (show Z.n ≤ (ch.dec c :: ch.coins cs).length from Nat.le_succ_of_le l'), pre_cons _ _ _ (Z.htp.2.trans l')]
    · rw [if_neg a]
end MaskedHiding.HidingStatements
