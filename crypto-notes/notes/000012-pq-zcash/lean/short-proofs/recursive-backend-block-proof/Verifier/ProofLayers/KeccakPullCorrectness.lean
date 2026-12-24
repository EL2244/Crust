import Verifier.ProofLayers.KeccakBatchSoundness
/-! TerminalVerifier.KeccakLayerWeights.pull computes the weights and constants of TerminalLayers.Ly.run on the Keccak layers. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace TerminalVerifier.KeccakLayerWeights
open Finset SampledLists.BuiltInstances SampledLists.TerminalLayers
variable {K : Type} [Field K] [Fintype K] [Algebra Z2 K]
local notation "up" => algebraMap Z2 K
def gateF (g : Gt) (P : K → ℕ → K) (cy w : ℕ → K) (j : ℕ) : K := ∑ t ∈ range (14 + g.pr.length), if t ∈ g.tr.getD (xo j) [] then g.term P cy w (ro j) t else 0
theorem tr_ok {g : Gt} (k : g.Ok) (x) : (g.tr.getD x []).Nodup ∧ ∀ t ∈ g.tr.getD x [], t < 11 + g.nl ∨ 14 ≤ t ∧ t < 14 + g.pr.length := by
  by_cases h : x < g.tr.length
  · rw [List.getD_eq_getElem _ _ h]; exact k.2.2 _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]; simp
theorem gate_dot {g : Gt} (k : g.Ok) (P cy w) (y : ℕ → Z2) : ∑ j ∈ range 3520, gateF g P cy w j * up (y j) = ∑ r ∈ range 320,
    (∑ x ∈ range 11, w (pos x r) * up (g.form x fun i => y (pos i r)) + ∑ l ∈ range g.nl, cy (g.lp l r) * up (g.form (11 + l) fun i => y (pos i r)) +
      ∑ p ∈ range g.pr.length, P (w (pos (g.pr.getD p (0, 0)).2 r)) (g.lp (g.pr.getD p (0, 0)).1 r) * up (g.form (14 + p) fun i => y (pos i r))) := by
  refine (sum_pos fun x r j => (∑ t ∈ range (14 + g.pr.length), if t ∈ g.tr.getD x [] then g.term P cy w r t else 0) * up (y j)).trans (sum_congr rfl fun r _ => ?_)
  refine Eq.trans (b := ∑ t ∈ range (11 + 3 + g.pr.length), g.term P cy w r t * up (g.form t fun i => y (pos i r))) ?_ ?_
  · simp only [Gt.form, map_sum, mul_sum, sum_mul, ite_mul, zero_mul, apply_ite up, map_zero, mul_ite, mul_zero]; exact sum_comm
  rw [sum_range_add, sum_range_add, ← sum_subset (range_subset_range.2 k.1) fun l m n => ?_]
  · refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine sum_congr rfl fun t m => ?_ <;> have := mem_range.1 m <;> have := k.1 <;>
      simp (disch := omega) only [Gt.term, if_pos, if_neg, Nat.add_sub_cancel_left]
  · rw [Gt.form, sum_eq_zero fun i _ => if_neg fun e => by have := (tr_ok k i).2 _ e; simp only [mem_range] at m n; omega]; simp
theorem id_gate (P cy w) {j} (h : j < 3520) : gateF (K := K) idG P cy w j = w j := by
  obtain ⟨a, -, c⟩ := pos_ok.2 j h
  rw [gateF, sum_eq_single (xo j) (fun t _ n => if_neg (by simp [idG, a, n])) (by simp; omega), if_pos (by simp [idG, a]), Gt.term, if_pos a, c]
/-- the next weights in Ly.run -/
def nuW {U G ua} [Fintype U] [Fintype G] (L : SampledLists.TerminalLayers.Ly U G ua) (e es : U → K) (wy wu : ℕ → K) (Φ : K → K) (u : G → K) : G → K :=
  ∑ n : Fin L.ns, (wy n • ∑ b, e b • upb K (L.Y n b) + wu n • ∑ b, es b • ∑ g, Φ (u g) • upb K (L.R n b g)) + ∑ g, u g • upb K (L.Ln g)
def Sup (a : Array F) : Prop := ∀ j, 3520 ≤ j → rd a j = 0
variable (f : GF) (ι : F → K) (X : K) (bs : ℕ → K)
structure Hom : Prop where
  zero : ι 0 = 0
  add : ∀ a b, ι (a + b) = ι a + ι b
  mul : ∀ a b, ι (f.mul a b) = ι a * ι b
  tpow : ∀ a n, ∀ j < n, ι (f.tpow a n)[j]! = X ^ j * ι a
  dual : ∀ a, ∀ j < f.s, ι (f.dual a)[j]! = ι a * bs j
variable {f ι X bs} (H : Hom f ι X bs)
include H
theorem lsum_ok (x a o) : ι (lsum x a o) = ∑ i ∈ range 64, ι (rd a (o + i)) * up (if x.toNat.testBit i then 1 else 0) := by
  unfold lsum; generalize 64 = n
  induction n with
  | zero => exact H.zero
  | succ n ih => rw [Nat.fold_succ, sum_range_succ, ← ih]; split <;> simp [H.add]
theorem gate_ok {g : Gt} (k : g.Ok) {phi : Map} {Φ : K → K} (hΦ : ∀ x, ι (phi x) = Φ (ι x)) (cu cy w) : (fun j => ι (rd (gate f g phi cu cy w) j)) =
    cut 3520 (gateF g (fun x u => Φ x * ι (rd cu u)) (fun u => ι (rd cy u)) fun j => ι (rd w j)) := funext fun j => by
  have fl : ∀ (t : Array F) (l : List ℕ) s, ι (l.foldl (fun s i => s + rd t i) s) = ι s + (l.map fun i => ι (rd t i)).sum := fun t l => by
    induction l with
    | nil => simp
    | cons i l ih => exact fun s => by rw [List.foldl_cons, ih, H.add, List.map_cons, List.sum_cons, add_assoc]
  simp only [gate, rd_tab, cut]
  by_cases e : j < 3520
  swap; · rw [if_neg e, if_neg (by split <;> omega), H.zero]
  rw [if_pos e, gateF]
  by_cases c : j < if g.tr.length ≤ 5 then 1600 else 3520
  swap; · rw [if_neg c, H.zero, List.getD_eq_default _ _ (by unfold xo; split_ifs at c ⊢ <;> omega)]; simp
  rw [if_pos c, fl, H.zero, zero_add, ← List.sum_toFinset _ (tr_ok k _).1, ← sum_filter]
  have := k.1
  refine sum_congr (Finset.ext fun t => ?_) fun t m => ?_
  · simp only [List.mem_toFinset, mem_filter, mem_range, iff_and_self]; exact fun m => by have := (tr_ok k _).2 t m; omega
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, (pos_ok.2 j e).2.1, dite_true, Option.getD_some, rd_tab, cut_lt (mem_range.1 (mem_filter.1 m).1),
      Gt.term, apply_ite ι, H.mul, hΦ]
theorem cucy_ok {s8} (hs : 0 < s8 ∧ 8 * s8 ≤ f.s) (E p) {n l z} (a : l < n) (b : z < 64) :
    ι (rd (cucy f s8 E p n).1 (64 * l + z)) = ι E.wu[(p + l) / s8 * 8 + z / 8]! * X ^ (8 * ((p + l) % s8) + z % 8) ∧
    ι (rd (cucy f s8 E p n).2 (64 * l + z)) = ι E.wy[(p + l) / s8 * 8 + z / 8]! * bs (8 * ((p + l) % s8) + z % 8) := by
  have c1 : p / s8 ≤ (p + l) / s8 := Nat.div_le_div_right (by omega)
  have c2 : (p + l) / s8 + 1 ≤ (p + n + s8 - 1) / s8 := by rw [← Nat.add_div_right _ hs.1]; exact Nat.div_le_div_right (by omega)
  have c3 := Nat.mod_lt (p + l) hs.1
  have k : ∀ g : ℕ → Array F, ((Array.range' (8 * (p / s8)) (8 * ((p + n + s8 - 1) / s8 - p / s8))).map g)[8 * ((p + l) / s8 - p / s8) + z / 8]! =
      g ((p + l) / s8 * 8 + z / 8) := fun g => by
    rw [getElem!_pos _ _ (by simp; omega), Array.getElem_map, Array.getElem_range']; congr 1; omega
  simp only [cucy, rd_tab, cut_lt (show 64 * l + z < 64 * n by omega), show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega,
    show (64 * l + z) % 8 = z % 8 by omega, k]
  exact ⟨(H.tpow _ _ _ (by omega)).trans (mul_comm ..), H.dual _ _ (by omega)⟩
variable (B : Sh) {E : Ly} {Φ : K →+ K} (hΦ : ∀ x, ι (E.phi x) = Φ (ι x)) (d : ℕ)
include hΦ
theorem pull_one (h) {S : Array F} (p : Sup S) : let c := cucy f B.s8 E (B.off d h) (5 * (B.g d h).nl)
    (fun j => ι (rd (pull f B E d h S) j)) = (B.pre d h).f (cut 3520 (gateF (B.g d h) (fun x u => Φ x * ι (rd c.1 u)) (fun u => ι (rd c.2 u))
      ((B.post d h).f fun j => ι (rd S j)))) ∧ Sup (pull f B E d h S) := by
  have cc : ∀ w : ℕ → K, idN.f (cut 3520 w) = cut 3520 w := fun w => funext fun j => ite_congr rfl cut_lt fun _ => rfl
  have cs : idN.f (fun j => ι (rd S j)) = fun j => ι (rd S j) := funext fun j => ite_eq_left_iff.2 fun n => by rw [p j (by omega), H.zero]
  have sg : ∀ g phi a b c, Sup (gate f g phi a b c) := fun _ _ _ _ _ j e => by rw [gate, rd_tab]; exact if_neg (by split <;> omega)
  have k := B.g_ok d h
  unfold pull Sh.pre Sh.post Sh.g at *
  cases e : B.gt d h with
  | none => simp only [ne_eq, not_true, and_false, ite_false, cc, cs, Option.getD_none]; exact ⟨cs.symm.trans (funext fun j => ite_congr rfl (fun e => by rw [id_gate _ _ _ e]) fun _ => rfl), p⟩
  | some g =>
    rw [e, Option.getD_some] at k
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true, Option.getD_some]
    by_cases a : h % 2 = 0
    · simp only [a, ite_true, not_true, false_and, ite_false, cs, ← gate_ok H k hΦ, rd_lT]
      exact ⟨funext fun j => (lN.nat ι H.add H.zero _ j).symm, fun j e => by rw [rd_lT]; exact if_neg (by omega)⟩
    · by_cases b : d % 2 = 0 <;> simp only [a, b, ite_true, ite_false, not_false_eq_true, and_self, and_false, cs, cc]
      · exact ⟨by rw [gate_ok H k hΦ, rd_iT, funext (iN.nat ι H.add H.zero _)], sg _ _ _ _ _⟩
      · exact ⟨gate_ok H k hΦ .., sg _ _ _ _ _⟩
variable (hs : 0 < B.s8 ∧ 8 * B.s8 ≤ f.s) {ua : List ℕ} (un : Grid ua → ℕ) {tail : ℕ → ℕ} {ps : ℕ → List (ℕ × ℕ)} (st : ∀ d, Steps (tail d) (B.nsy d) (ps d))
omit H hΦ in
theorem dot_res (u : ℕ → ℕ → K) (y : B.G → Z2) : (fun w : B.G => u w.1 w.2) ⬝ᵥ upb K y = ∑ h : Fin (2 * (B.mm * B.C)), ∑ j ∈ range 3520, u h j * up (Sh.res y h j) := by
  rw [dotProduct, Fintype.sum_prod_type]
  exact sum_congr rfl fun h _ => by rw [Finset.sum_range]; simp [Sh.res, upb]
omit H hΦ in
theorem dot_ext {G} [Fintype G] [DecidableEq G] {a b : G → K} (e : ∀ y, a ⬝ᵥ upb K y = b ⬝ᵥ upb K y) : a = b := funext fun w => by
  simpa [dotProduct, upb, Pi.single_apply, apply_ite up] using e (Pi.single w 1)
omit H hΦ in
theorem nu_dot {U G ua} [Fintype U] [Fintype G] (L : SampledLists.TerminalLayers.Ly U G ua) (e es : U → K) (wy wu Φ u y) : nuW L e es wy wu Φ u ⬝ᵥ upb K y =
    ∑ n : Fin L.ns, ∑ b, (wy n * (e b * up (L.Y n b ⬝ᵥ y)) + wu n * (es b * ∑ g, Φ (u g) * up (L.R n b g ⬝ᵥ y))) + ∑ g, u g * up (L.Ln g ⬝ᵥ y) := by
  simp only [nuW, add_dotProduct, sum_dotProduct, smul_dotProduct, up_dot, smul_eq_mul, sum_add_distrib, ← mul_sum]
omit H hΦ in
theorem mat' (T : Nt) {w : ℕ → K} (z : ∀ j, 3520 ≤ j → w j = 0) (j) : T.f w j = ∑ i : Fin 3520, w i * up (T.f δ j i) := by
  rw [← Finset.sum_range fun i => w i * up (T.f δ j i), ← Nt.mat]
  exact congrArg (T.f · j) (funext fun j => (ite_eq_left_iff.2 fun n => (z j (by omega)).symm).symm)
omit H hΦ in
theorem ln_dot (u : ℕ → K) (z : ∀ j, 3520 ≤ j → u j = 0) (y h) : ∑ j : Fin 3520, u j * up ((B.lay hs un st d).Ln (h, j) ⬝ᵥ y) =
    ∑ r ∈ range 320, ∑ x ∈ range 11, (B.post d h).f u (pos x r) * up (B.fm d h x r y) := by
  rw [← sum_pos fun x r j => (B.post d h).f u j * up (B.fm d h x r y)]
  simp only [Sh.lay, mat' _ z, sum_dotProduct, smul_dotProduct, vec_dot, map_sum, smul_eq_mul, map_mul, mul_sum, sum_mul, mul_assoc]
  exact sum_comm
omit H hΦ in
theorem r_dot (u : ℕ → ℕ → K) (t : B.T d) (z : ∀ j, 3520 ≤ j → u t.1 j = 0) (y) : ∑ g : B.G, Φ (u g.1 g.2) * up (B.R0 d t g ⬝ᵥ y) = ∑ p ∈ range (B.g d t.1).pr.length,
    if ((B.g d t.1).pr.getD p (0, 0)).1 = t.2.1 then Φ ((B.post d t.1).f (u t.1) (pos ((B.g d t.1).pr.getD p (0, 0)).2 t.2.2)) * up (B.fm d t.1 (14 + p) t.2.2 y) else 0 := by
  rw [Fintype.sum_prod_type, sum_eq_single t.1 (fun b _ n => sum_eq_zero fun _ _ => by rw [Sh.R0, if_neg n, zero_dotProduct, map_zero, mul_zero]) (by simp)]
  simp only [Sh.R0, ite_true, sum_dotProduct, apply_ite (· ⬝ᵥ y), zero_dotProduct, smul_dotProduct, vec_dot, smul_eq_mul, map_sum, apply_ite up, map_zero, map_mul,
    mul_sum, mul_ite, mul_zero]
  refine sum_comm.trans (sum_congr rfl fun p _ => ?_)
  split
  · rw [← (B.post d t.1).nat Φ Φ.map_add Φ.map_zero, mat' _ fun j e => by rw [z j e, map_zero], sum_mul]; simp only [mul_assoc]
  · exact sum_const_zero
/-- weights -/
theorem pull_ok (S : ℕ → Array F) (p : ∀ h, Sup (S h)) : nuW (B.lay hs un st d) (fun b => bs b) (fun b => X ^ b.1) (fun n => ι E.wy[n]!) (fun n => ι E.wu[n]!) Φ
    (fun w => ι (rd (S w.1) w.2)) = fun w => ι (rd (pull f B E d w.1 (S w.1)) w.2) := by
  refine dot_ext fun y => ?_
  have z : ∀ h j, 3520 ≤ j → ι (rd (S h) j) = 0 := fun h j e => by rw [p h j e, H.zero]
  rw [dot_res B fun h j => ι (rd (pull f B E d h (S h)) j), nu_dot]
  have := sum_ext (B.plc_inj hs d) (fun t => vec (B.fm d t.1 (11 + t.2.1) t.2.2)) (B.R0 d) (fun n b a r => ι E.wy[n.1]! * (bs b * up (a ⬝ᵥ y)) +
    ι E.wu[n.1]! * (X ^ b.1 * ∑ g, Φ (ι (rd (S g.1) g.2)) * up (r g ⬝ᵥ y))) fun _ _ => by simp only [Pi.zero_apply, zero_dotProduct, map_zero, mul_zero, sum_const_zero, add_zero]
  refine (congrArg₂ (· + ·) (this.trans (Fintype.sum_sigma _)) (Fintype.sum_prod_type _)).trans (sum_add_distrib.symm.trans (sum_congr rfl fun h _ => ?_))
  have c := fun t : Fin (B.g d h).nl × Fin 320 => cucy_ok H hs E (B.off d h) (z := t.2 % 64) (Nat.lt_of_add_lt_add_left (B.lane_lt ⟨h, t⟩)) (by omega)
  refine Eq.trans ?_ (((sum_congr rfl fun j _ => congrArg (· * _) (congrFun (pull_one H B hΦ d h (p h)).1 j)).trans (Nt.dot ..)).trans (gate_dot (B.g_ok d h) ..)).symm
  simp only [sum_add_distrib]
  refine (add_comm ..).trans (Eq.trans (congrArg₂ _ (ln_dot B d hs un st _ (z h) y h) (congrArg₂ _ ?_ ?_)) (add_assoc ..).symm)
  · refine (Fintype.sum_prod_type_right _).trans (Eq.trans ?_ (Finset.sum_range _).symm)
    refine sum_congr rfl fun r _ => Eq.trans ?_ (Finset.sum_range _).symm
    refine sum_congr rfl fun l _ => ?_
    rw [Gt.lp, (c (l, r)).2, vec_dot, mul_assoc, Nat.mod_mod_of_dvd _ (by omega)]; rfl
  · refine Eq.trans (sum_congr rfl fun t _ => ?_) (B.sum_T d h fun p l r => Φ ((B.post d h).f (fun j => ι (rd (S h) j)) (pos ((B.g d h).pr.getD p (0, 0)).2 r)) *
      ι (rd (cucy f B.s8 E (B.off d h) (5 * (B.g d h).nl)).1 ((B.g d h).lp l r)) * up (B.fm d h (14 + p) r y))
    rw [r_dot B d (fun h j => ι (rd (S h) j)) ⟨h, t⟩ (z h), Gt.lp, (c t).1, Nat.mod_mod_of_dvd _ (by omega)]
    simp only [mul_sum, mul_ite, mul_zero]
    exact sum_congr rfl fun p _ => ite_congr rfl (fun _ => by simp only [Sh.plc, Sh.lane]; ring) fun _ => rfl
omit hΦ in
theorem tv_kc (w : Grid ua → K) (A : ℕ → Array F) (q : ℕ → Prop) [DecidablePred q] : tv w (fun g : B.G => ι (rd (A g.1) g.2)) (B.kc un d q) =
    ∑ h : Fin (2 * (B.mm * B.C)), if q h ∧ B.gt d h ≠ none then (∑ i with B.here un i h, w i) * ι (lsum (B.rcd d h) (A h) 0) else 0 := by
  simp only [tv, dot_res B fun h j => ι (rd (A h) j), mul_sum]
  refine sum_comm.trans (sum_congr rfl fun h _ => ?_)
  simp only [← mul_sum, sum_filter, sum_mul, lsum_ok H, zero_add]
  split
  · next c =>
    refine sum_congr rfl fun i _ => ?_
    split
    · next e =>
      refine congrArg _ (Eq.trans (sum_congr rfl fun j m => by simp only [Sh.res, h.2, mem_range.1 m, and_self, dite_true, Sh.kc, e, c, true_and, ne_eq, not_false_eq_true])
        (sum_subset (range_subset_range.2 (by omega)) fun j _ n => ?_).symm)
      rw [Nat.testBit_lt_two_pow ((UInt64.toNat_lt _).trans_le (Nat.pow_le_pow_right two_pos (by simpa using n)))]; simp
    · next e => simp [Sh.res, Sh.kc, e]
  · next c => exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (sum_eq_zero fun j m => by
      rw [Sh.res, dif_pos ⟨h.2, mem_range.1 m⟩, Sh.kc, if_neg fun e => c ⟨e.2.1, e.2.2.1⟩]; simp)
end TerminalVerifier.KeccakLayerWeights
#print axioms TerminalVerifier.KeccakLayerWeights.pull_ok
