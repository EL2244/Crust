import LossyFunctions.Permutable.Correctness
import LossyFunctions.Permutable.Symmetry
import Shared.Cryptography.Pseudorandom.Functions

/-!
# Running times

A path is exponentially long, so it is never written out. It is a subroutine that receives a place in binary.
-/

noncomputable section
namespace LossyFunctions.Permutable
open Complexity Cryptography

set_option synthInstance.maxSize 1000

variable {γ : Type} {e : γ → Tree} {k l m h j y z : γ → ℕ}

/-! ## The numbers stay short, even with a malformed key -/

/-- A midpoint is never above both `B` and the two ends. -/
def Rule.AtMost (q : Rule) (B : ℕ) : Prop := ∀ i u a b, q i u a b ≤ max B (max a b)

theorem Rule.AtMost.fill_le {q : Rule} {H B C z : ℕ} {R : ℕ → ℕ} (hq : q.AtMost B) (le : B ≤ C)
    (hR : ∀ u ≤ z + 1, R u ≤ C) : fill q H R z ≤ C := by
  induction H generalizing R with
  | zero => exact hR z z.le_succ
  | succ H ih =>
    refine ih fun u _ => ?_
    unfold interleave
    split_ifs
    exacts [hR _ (by omega), (hq ..).trans (max_le le (max_le (hR _ (by omega)) (hR _ (by omega))))]

theorem Rule.AtMost.merge_le {q : Rule} {B h m x z : ℕ} (hq : q.AtMost B) (low : h ≤ m) (near : x ≤ z) :
    q.merge h x ≤ B + (z + 1) * 2 ^ m :=
  hq.fill_le (Nat.le_add_right _ _) fun _ _ =>
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right Nat.two_pos low)).trans (Nat.le_add_left _ _)

theorem search_lt {P : ℕ → Prop} [DecidablePred P] {b i : ℕ} : search P b i < 2 ^ i := by
  induction i with
  | zero => exact Nat.one_pos
  | succ i ih => rw [search]; split_ifs <;> omega

theorem place_lt_pow {m B z j : ℕ} {R : ℕ → ℕ → ℕ} (low : ∀ j z, R j z ≤ B + (z + 1) * 2 ^ m) :
    place m R z j < (z + 1) * (B + 2 ^ m + 2 ^ m + 2) ^ j := by
  induction j with
  | zero => simp [place]
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, place, deal]
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ (Nat.add_one_le_of_lt ih))
    generalize place m R z j = x
    have := low j x
    have := Nat.pow_le_pow_right Nat.two_pos (show m - 1 - j ≤ m by omega)
    have := Nat.le_mul_of_pos_left (n := x + 1) B x.succ_pos
    have := Nat.le_mul_of_pos_left (n := x + 1) (2 ^ m) x.succ_pos
    have block := Nat.div_mul_le_self x (2 * 2 ^ (m - 1 - j))
    rw [mul_left_comm] at block
    simp only [mul_add]
    split_ifs <;> omega

/-! ## Paths -/

/-- The rule can be called as a subroutine. -/
structure FastRule (e : γ → Tree) (q : γ → Rule) : Prop where
  call ⦃δ : Type⦄ ⦃e' : δ → Tree⦄ ⦃c : δ → γ⦄ ⦃i u a b : δ → ℕ⦄ : (PTree e' fun d => e (c d)) → PTime e' i → BTime e' u →
    BTime e' a → BTime e' b → BTime e' fun d => q (c d) (i d) (u d) (a d) (b d)

/-- So can the path of each round. -/
structure FastPaths (e : γ → Tree) (R : γ → ℕ → ℕ → ℕ) : Prop where
  call ⦃δ : Type⦄ ⦃e' : δ → Tree⦄ ⦃c : δ → γ⦄ ⦃j z : δ → ℕ⦄ : (PTree e' fun d => e (c d)) → PTime e' j → BTime e' z →
    BTime e' fun d => R (c d) (j d) (z d)

/-- From the heights at the ends of the interval of length `2 ^ (i + 1)` around `z` to those of the half that holds
`z`. -/
def narrow (q : Rule) (z i : ℕ) (ends : Binary ℕ × Binary ℕ) : Binary ℕ × Binary ℕ :=
  if z / 2 ^ i % 2 = 0 then (ends.1, ⟨q i (z / 2 ^ i / 2) ends.1.val ends.2.val⟩)
  else (⟨q i (z / 2 ^ i / 2) ends.1.val ends.2.val⟩, ends.2)

theorem Obeys.narrow {q : Rule} {H i : ℕ} {Q : ℕ → ℕ} (h : Obeys q H Q) (lt : i < H) (z : ℕ) :
    narrow q z i (⟨Q (z / 2 ^ (i + 1) * 2 ^ (i + 1))⟩, ⟨Q ((z / 2 ^ (i + 1) + 1) * 2 ^ (i + 1))⟩) =
      (⟨Q (z / 2 ^ i * 2 ^ i)⟩, ⟨Q ((z / 2 ^ i + 1) * 2 ^ i)⟩) := by
  simp only [Permutable.narrow, div_two_pow_succ, ← h i lt]
  simp only [center, mul_two_pow_succ]
  split_ifs <;> congr 4 <;> omega

theorem btime_merge {q : γ → Rule} {B : γ → ℕ} (hq : FastRule e q) (hB : BTime e B)
    (bound : ∀ c, (q c).AtMost (B c)) (hh : PTime e h) (hz : BTime e z) :
    BTime e fun c => (q c).merge (h c) (z c) := by
  let ends (c : γ) (i : ℕ) : Binary ℕ × Binary ℕ :=
    (⟨(q c).merge (h c) (z c / 2 ^ i * 2 ^ i)⟩, ⟨(q c).merge (h c) ((z c / 2 ^ i + 1) * 2 ^ i)⟩)
  have below := SmallIf.le_binary (e := e) (n := fun c => B c + (z c + 2 ^ (h c + 1) + 1) * 2 ^ h c) (by polytime)
  obtain ⟨b, hb, short⟩ := below.prod below
  have walk := PTime.recurrence_of_small (e := e) (σ := fun c d => ends c (h c + 1 - d)) (n := fun c => h c + 1)
    (f := fun c d => narrow (q c) (z c) (h c - d))
    (fun c d lt => by
      rw [Nat.add_sub_add_right, show h c + 1 - d = h c - d + 1 by omega]
      exact (obeys_fill.narrow (by omega) _).symm)
    (by polytime) (by simp only [ends, Nat.sub_zero, Rule.merge, fill_mul]; polytime)
    (by unfold narrow; polytime [hq.call, PTree.self]) hb fun c d _ => short c _ (by
      have := Nat.div_mul_le_self (z c) (2 ^ (h c + 1 - d))
      have := Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le (h c + 1) d)
      exact ⟨(bound c).merge_le le_rfl (Nat.le_add_right_of_le ‹_›),
        (bound c).merge_le le_rfl (by rw [add_one_mul]; omega)⟩)
  exact walk.fst.congr fun c => by simp [ends]

/-! ## Dealing -/

section
variable {R : γ → ℕ → ℕ → ℕ} {B : γ → ℕ}

theorem btime_gather (hR : FastPaths e R) (hm : PTime e m) (hj : PTime e j) (hy : BTime e y) (hz : BTime e z) :
    BTime e fun c => gather (m c) (y c) (R c (j c)) (z c) :=
  BTime.recurrence (σ := fun c => search _ (m c)) (n := m) (k := m)
    (fun c i s => if z c / (2 * y c) * y c + (if z c % (2 * y c) < y c then (2 * s + 1) * 2 ^ (m c - (i + 1)) -
      R c (j c) ((2 * s + 1) * 2 ^ (m c - (i + 1))) else y c + R c (j c) ((2 * s + 1) * 2 ^ (m c - (i + 1)))) ≤ z c
      then 2 * s + 1 else 2 * s)
    (fun _ _ _ => rfl) hm.pbound (fun _ _ le => search_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos le)) hm (.const 0)
    (by polytime [hR.call, PTree.self])

theorem FastPaths.pull {δ : Type} {e' : δ → Tree} (hR : FastPaths e R) (c : δ → γ) (hc : PTree e' fun d => e (c d)) :
    FastPaths e' fun d => R (c d) := ⟨fun _ _ d _ _ hd => hR.call (hc.pull d hd)⟩

theorem btime_source (hR : FastPaths e R) (hm : PTime e m) (hz : BTime e z) (lt : ∀ c, z c < 2 ^ m c) :
    BTime e fun c => source (m c) (R c) (z c) (m c) :=
  BTime.recurrence (σ := fun c => source (m c) (R c) (z c)) (fun c i => gather (m c) (2 ^ i) (R c (m c - 1 - i)))
    (fun _ _ _ => rfl) hm.pbound (fun c i _ => by cases i; exacts [lt c, search_lt]) hm hz
    (btime_gather (hR.pull _ (by polytime [PTree.self])) (by polytime) (by polytime) (by polytime) (by polytime))

theorem btime_place (hR : FastPaths e R) (hB : BTime e B) (low : ∀ c j z, R c j z ≤ B c + (z + 1) * 2 ^ m c)
    (hm : PTime e m) (hz : BTime e z) (hj : PTime e j) :
    BTime e fun c => place (m c) (R c) (z c) (j c) := by
  obtain ⟨l, hl, lt⟩ :=
    BTime.exists_length (e := e) (n := fun c => (z c + 1) * (B c + 2 ^ m c + 2 ^ m c + 2) ^ j c) (by polytime)
  exact BTime.recurrence (σ := fun c => place (m c) (R c) (z c)) (fun c i => deal (2 ^ (m c - 1 - i)) (R c i))
    (fun _ _ _ => rfl) hl.pbound (fun c i le => ((place_lt_pow (low c)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) le))).trans (lt c)) hj hz
    (by unfold deal; polytime [hR.call, PTree.self])

theorem ptime_parting (hR : FastPaths e R) (hB : BTime e B) (low : ∀ c j z, R c j z ≤ B c + (z + 1) * 2 ^ m c)
    (hm : PTime e m) (hy : BTime e y) :
    PTime e fun c => parting (m c) (R c) (y c) := by
  obtain ⟨parts, hparts, same⟩ : ∃ parts : ∀ c, Fin (m c) → Bool, PTime e parts ∧
      ∀ c i, parts c i ↔ Parts (R c i) (place (m c) (R c) (y c) i) := by
    have hz := btime_place (e := ext e fun c => Fin (m c)) (m := fun p => m p.1) (z := fun p => y p.1) (j := fun p => p.2)
      (hR.pull Sigma.fst ptree_ext) hB.weaken (fun p => low p.1) (by polytime) (by polytime) (by polytime)
    have at_ {z : (Σ c, Fin (m c)) → ℕ} :=
      hR.call (e' := ext e fun c => Fin (m c)) (j := fun p => p.2) (z := z) ptree_ext (by polytime)
    have test : PDec (ext e fun c => Fin (m c)) fun p => Parts (R p.1 p.2) (place (m p.1) (R p.1) (y p.1) p.2) :=
      .neBinary ((at_ hz).addNat (at_ (hz.addNat (.const 2)))) ((BTime.const 2).mulNat (at_ (hz.addNat (.const 1))))
    exact ⟨fun c i => decide (Parts (R c i) (place (m c) (R c) (y c) i)), by ptime, by simp⟩
  refine (BTime.of_pdec_le (PDec.congr (p := fun p => p.2.val ≤ m p.1 ∧ ∀ i, parts p.1 i → p.2.val ≤ i.val)
    (by polytime) fun p => ?_) hm.btime fun _ => parting_le).ptime (hm.pbound.of_le fun _ => parting_le)
  simp only [same]
  exact ⟨fun h => ⟨h.trans parting_le, fun i parts => not_lt.1 fun lt => (le_parting_iff.1 h i lt).2 parts⟩,
    fun h => le_parting_iff.2 fun i lt => ⟨by omega, fun parts => absurd (h.2 ⟨i, by omega⟩ parts) (not_le.2 lt)⟩⟩

theorem btime_number {x : ∀ c, Str (m c)} (hm : PTime e m) (hx : PTime e x) : BTime e fun c => number (x c) := by
  unfold number
  polytime

theorem ptime_ofNumber (hm : PTime e m) (hz : BTime e z) : PTime e fun c => ofNumber (m c) (z c) := by
  unfold ofNumber bin binDigit
  polytime

theorem ptime_shuffle {x : ∀ c, Str (m c)} (hR : FastPaths e R) (hm : PTime e m) (hx : PTime e x) :
    PTime e fun c => shuffle (R c) (x c) :=
  ptime_ofNumber hm (btime_source hR hm (btime_number hm hx) fun _ => number_lt _)

theorem ptime_unshuffle {x : ∀ c, Str (m c)} (hR : FastPaths e R) (hB : BTime e B)
    (low : ∀ c j z, R c j z ≤ B c + (z + 1) * 2 ^ m c) (hm : PTime e m) (hx : PTime e x) :
    PTime e fun c => unshuffle (R c) (x c) :=
  ptime_ofNumber hm (btime_place hR hB low hm (btime_number hm hx) hm)

end

/-! ## Keys -/

section Bounds
variable (S : MidpointSampler) {k : ℕ} (G : Str k → Str k × Str k)

theorem atMost_ruleOf (leaf : ℕ → Str k → Str k) (B : ℕ) : (ruleOf S G leaf).AtMost B :=
  fun _ _ _ _ => le_max_of_le_right (S.le_max ..)

theorem atMost_puncturedRule (y : ℕ) (key : PuncturedRound k) : (puncturedRule S G y key).AtMost (2 ^ (k + 2)) := by
  intro i u a b
  unfold puncturedRule
  split_ifs
  exacts [le_max_of_le_left (num_lt _).le, atMost_ruleOf S G _ _ i u a b]

theorem merges_le (m B : ℕ) (rounds : Forest k) (j z : ℕ) : merges S G m rounds j z ≤ B + (z + 1) * 2 ^ m :=
  (atMost_ruleOf S G _ B).merge_le (by omega) le_rfl

theorem permutedMerges_le (m : ℕ) (key : PermutedKey k) (j z : ℕ) :
    permutedMerges S G m key j z ≤ 2 ^ (k + 2) + (z + 1) * 2 ^ m := by
  unfold permutedMerges
  split_ifs
  exacts [(atMost_puncturedRule S G _ _).merge_le (by omega) le_rfl, merges_le S G m _ _ j z]

end Bounds

variable (S : MidpointSampler) {G : ∀ k, Str k → Str k × Str k}

theorem ptime_parity (hz : BTime e z) : PTime e fun c => z c % 2 :=
  .modBinary hz (.const 2) fun _ => Nat.two_pos

theorem ptime_heights {q : γ → Rule} {swap : γ → Bool} (hq : FastRule e q) (bound : ∀ c, (q c).AtMost 0) (hk : PTime e k)
    (hswap : PTime e swap) (hh : PTime e h) (hy : BTime e y) :
    PTime e fun c => heights (k c) (y c) (reflectIf (swap c) (y c) ((q c).merge (h c))) := by
  obtain ⟨R, hR, same⟩ : ∃ R, FastPaths e R ∧ ∀ c h, (q c).merge h = R c h :=
    ⟨fun c => (q c).merge, ⟨fun _ _ c _ _ hc => btime_merge ⟨fun _ _ d _ _ _ _ hd => hq.call (hc.pull d hd)⟩
      (.const 0) fun _ => bound _⟩, fun _ _ => rfl⟩
  unfold heights reflectIf reflect
  simp only [same]
  polytime [hR.call, PTree.self]

theorem ptime_coinHeights {swap : γ → Bool} {coins : ∀ c, Fin (2 * k c) → Str (S.coins (k c))} (hk : PTime e k)
    (hswap : PTime e swap) (hh : PTime e h) (hy : BTime e y) (hcoins : PTime e coins) :
    PTime e fun c => coinHeights S (swap c) (h c) (y c) (coins c) := by
  refine ptime_heights ⟨fun δ e' c i u a b hc hi hu ha hb => ?_⟩ (fun c i u a b => ?_) hk hswap hh hy
  · have := hk.pull c hc
    have := hy.pull c hc
    have := hcoins.pull c hc
    polytime [S.btime_draw, S.ptime_coins, ptime_parity]
  · unfold coinRule
    split_ifs
    exacts [le_max_of_le_right (S.le_max ..), Nat.zero_le _]

variable (fast : Efficient G)
include fast

theorem ptime_seeds ⦃γ : Type⦄ ⦃e : γ → Tree⦄ ⦃k l : γ → ℕ⦄ ⦃seed : ∀ c, Str (k c)⦄ (hk : PTime e k) (hl : PTime e l)
    (hseed : PTime e seed) : PTime e fun c => seeds (G (k c)) (l c) (seed c) := by
  simp only [seeds, copath]
  ptime [ptime_ggm fast]

theorem ptime_stretch ⦃γ : Type⦄ ⦃e : γ → Tree⦄ ⦃k l : γ → ℕ⦄ ⦃seed : ∀ c, Str (k c)⦄ (hk : PTime e k) (hl : PTime e l)
    (hseed : PTime e seed) : PTime e fun c => stretch (G (k c)) (l c) (seed c) := by
  unfold stretch
  ptime [ptime_seeds fast]

theorem ptime_forest {key : ∀ c, Str (k c)} (hk : PTime e k) (hkey : PTime e key) :
    PTime e fun c => forest (G (k c)) (key c) := by
  unfold forest
  ptime [ptime_seeds fast]

theorem fastRule_rule {roots : ∀ c, Fin (2 * k c) → Str (k c)} (hk : PTime e k) (hroots : PTime e roots) :
    FastRule e fun c => rule S (G (k c)) (roots c) := by
  refine ⟨fun δ e' c i u a b hc hi hu ha hb => ?_⟩
  have := hk.pull c hc
  have := hroots.pull c hc
  polytime [S.btime_draw, S.ptime_coins, ptime_parity, ptime_stretch fast, ptime_ggm fast]

theorem fastRule_puncturedRule {key : ∀ c, PuncturedRound (k c)} (hk : PTime e k) (hy : BTime e y) (hkey : PTime e key) :
    FastRule e fun c => puncturedRule S (G (k c)) (y c) (key c) := by
  have rest ⦃γ : Type⦄ ⦃e : γ → Tree⦄ ⦃k : γ → ℕ⦄ ⦃key : ∀ c, PuncturedKey 1 (k c) (Str (k c))⦄ ⦃x : ∀ c, Str (k c)⦄
      (hk : PTime e k) (hkey : PTime e key) (hx : PTime e x) : PTime e fun c => ggmPunctured (G (k c)) (key c) (x c) := by
    unfold ggmPunctured
    ptime [ptime_ggm fast, pdec_isPrefix]
  refine ⟨fun δ e' c i u a b hc hi hu ha hb => ?_⟩
  have := hk.pull c hc
  have := hy.pull c hc
  have := hkey.pull c hc
  polytime [S.btime_draw, S.ptime_coins, ptime_parity, ptime_stretch fast, rest]

theorem fastPaths_merges {rounds : ∀ c, Forest (k c)} (hk : PTime e k) (hm : PTime e m) (hrounds : PTime e rounds) :
    FastPaths e fun c => merges S (G (k c)) (m c) (rounds c) := by
  refine ⟨fun δ e' c j z hc hj hz => ?_⟩
  have hk := hk.pull c hc
  have := hm.pull c hc
  have := hrounds.pull c hc
  exact btime_merge (fastRule_rule S fast hk (by polytime)) (.const 0) (fun _ => atMost_ruleOf S _ _ _) (by polytime) hz

theorem fastPaths_permutedMerges {key : ∀ c, PermutedKey (k c)} (hk : PTime e k) (hm : PTime e m) (hkey : PTime e key) :
    FastPaths e fun c => permutedMerges S (G (k c)) (m c) (key c) := by
  refine ⟨fun δ e' c j z hc hj hz => ?_⟩
  have others := (fastPaths_merges S fast hk hm hkey.fst).call hc hj hz
  have hk := hk.pull c hc
  have := hm.pull c hc
  have := hkey.pull c hc
  exact .ite (by polytime) (btime_merge (B := fun d => 2 ^ (k (c d) + 2))
    (fastRule_puncturedRule S fast hk (by polytime) (by polytime)) (by polytime) (fun _ => atMost_puncturedRule S _ _ _)
    (by polytime) hz) others

theorem ptime_punctureAt {swap : γ → Bool} {rounds : ∀ c, Forest (k c)} (hk : PTime e k) (hm : PTime e m)
    (hswap : PTime e swap) (hy : BTime e y) (hj : PTime e j) (hrounds : PTime e rounds) :
    PTime e fun c => punctureAt S (G (k c)) (m c) (swap c) (y c) (j c) (rounds c) := by
  obtain ⟨z, hz, same⟩ : ∃ z : γ → ℕ, BTime e z ∧
      ∀ c, place (m c) (merges S (G (k c)) (m c) (rounds c)) (y c) (j c) = z c :=
    ⟨_, btime_place (fastPaths_merges S fast hk hm hrounds) (.const 0) (fun _ => merges_le S _ _ _ _) hm hy hj,
      fun _ => rfl⟩
  have puncture ⦃γ : Type⦄ ⦃e : γ → Tree⦄ ⦃k : γ → ℕ⦄ ⦃root : ∀ c, Str (k c)⦄ ⦃x : ∀ c, Fin 1 → Str (k c)⦄
      (hk : PTime e k) (hroot : PTime e root) (hx : PTime e x) :
      PTime e fun c => ggmPuncture (G (k c)) (root c) (x c) := by
    unfold ggmPuncture
    ptime [ptime_ggm fast]
  simp only [punctureAt, punctureRound, same]
  exact .pair (by polytime) (.pair (by polytime) (.pair (by polytime) (.pair (by polytime [puncture])
    (ptime_heights (fastRule_rule S fast hk (by polytime)) (fun _ => atMost_ruleOf S _ _ _) hk hswap (by polytime) hz))))

theorem ptime_permutedKey {swap : γ → Bool} {rounds : ∀ c, Forest (k c)} (hk : PTime e k) (hm : PTime e m)
    (hswap : PTime e swap) (hy : BTime e y) (hrounds : PTime e rounds) :
    PTime e fun c => permutedKey S (G (k c)) (m c) (swap c) (y c) (rounds c) :=
  ptime_punctureAt S fast hk hm hswap hy
    (ptime_parting (fastPaths_merges S fast hk hm hrounds) (.const 0) (fun _ => merges_le S _ _ _ _) hm hy) hrounds

end LossyFunctions.Permutable
