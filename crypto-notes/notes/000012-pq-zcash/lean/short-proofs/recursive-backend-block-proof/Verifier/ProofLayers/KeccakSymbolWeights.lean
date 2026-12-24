import Verifier.ProofLayers.KeccakRunRefinement
/-! TerminalVerifier.KeccakLayerWeights.syms: its size and entries (syms_eq), and its entry at sn p as a weighted sum over the cells cl (syms_ok). -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace TerminalVerifier.KeccakLayerWeights
open Finset SampledLists SampledLists.Pt SampledLists.BuiltInstances SampledLists.TerminalLayers TerminalVerifier.FieldLiftQuotients
variable {f K : GF} [Fact (f.ok = true)] [Fact (K.ok = true)] (B : Sh) {ua : List ℕ} {P : Type} (sn : P → ℕ)
open Classical in
/-- the cell of bit j of state k of unit i; sn numbers the symbols -/
noncomputable def cl (n : ℕ) (i : Grid ua) (k j : ℕ) : Option (P × Fin n) := let h := num ua i / B.up; let w := k * 200 + j / 8
  if e : w < B.so[h]! ∧ num ua i % B.up * B.pl + w % B.pl < n ∧ ∃ p, B.sb h + (w / B.pl * 8 + j % 8) = sn p then some (e.2.2.choose, ⟨_, e.2.1⟩) else none
theorem rd_app (o a : Array F) (n) : K.i (rd (o ++ a) n) = K.i (rd o n) + if o.size ≤ n then K.i (rd a (n - o.size)) else 0 := by
  simp only [rd, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split
  · rw [if_neg (by omega), add_zero]
  · rw [if_pos (by omega), Array.getElem?_eq_none (xs := o) (by omega)]; simp
theorem blk {M} [AddCommMonoid M] {pl} (h : 0 < pl) (so j) (G : ℕ → ℕ → M) : ∑ w ∈ range so, ∑ e ∈ range 8, (if w / pl * 8 + e = j then G w e else 0) =
    ∑ v ∈ range (min pl (so - j / 8 * pl)), G (j / 8 * pl + v) (j % 8) := by
  refine (sum_of_injOn (j / 8 * pl + ·) (fun _ _ _ _ => Nat.add_left_cancel) (fun v m => mem_range.2 (by have := mem_range.1 m; dsimp only; omega))
    (fun w m n => sum_eq_zero fun e y => if_neg fun z => n ⟨w % pl, ?_, ?_⟩) fun v m => ?_).symm
  iterate 2
    have := mem_range.1 m; have := mem_range.1 y; have := Nat.mod_lt w h; have := Nat.div_add_mod' w pl
    rw [show j / 8 = w / pl by omega]; simp only [coe_range, Set.mem_Iio]; omega
  rw [(dm (mem_range.2 (lt_min_iff.1 (mem_range.1 m)).1)).1, sum_eq_single (j % 8) (fun e y n => if_neg (by have := mem_range.1 y; omega)) (by simp; omega), if_pos (by omega)]
variable {B} (hp : 0 < B.pl) {ph : Map} (T : f.K →+ K.K) (hT : ∀ a, K.i (ph a) = T (f.i a)) (w : Array F) (r : Array (Array F))
include hp hT
theorem syms_eq (n) : (syms f K B w r ph).size = B.sb (B.nu / B.up) ∧ K.i (rd (syms f K B w r ph) n) = ∑ h ∈ range (B.nu / B.up), ∑ x ∈ range B.so[h]!, ∑ e ∈ range 8, if B.sb h + (x / B.pl * 8 + e) = n then
    ∑ u ∈ range B.up, K.i K.bs[u * B.pl + x % B.pl]! * T (f.i (rd w (h * B.up + u)) * f.i (rd (r.getD (x / 200) #[]) (x % 200 * 8 + e))) else 0 := by
  unfold syms; generalize B.nu / B.up = m
  induction m with
  | zero => exact ⟨rfl, GF.i_zero⟩
  | succ m ih =>
    rw [Nat.fold_succ, sum_range_succ, ← ih.2, rd_app, ih.1]
    refine ⟨by rw [Sh.sb, Nat.fold_succ, Array.size_append, ih.1, pmap_eq _ _ (by omega)]; simp [Sh.sb], congrArg _ ?_⟩
    split
    swap; · exact (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg (by omega)).symm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ‹_›
    simp only [Nat.add_left_cancel_iff, Nat.add_sub_cancel_left, blk hp]
    rw [rd, getD_pmap _ (by omega)]
    split
    swap
    · have : B.so[m]! ≤ j / 8 * B.pl := by
        have := (Nat.div_lt_iff_lt_mul hp).1 (show (B.so[m]! + B.pl - 1) / B.pl < j / 8 + 1 by omega); rw [add_one_mul] at this; omega
      rw [Nat.sub_eq_zero_of_le this]; simp
    rw [i_sum]
    refine sum_congr rfl fun v y => ?_
    have y := (lt_min_iff.1 (mem_range.1 y)).1
    rw [pmap_get _ y, (dm (mem_range.2 y)).2]
    refine GF.map_lin GF.i_zero GF.i_add (.mk' (fun a => ∑ u ∈ range B.up, K.i K.bs[u * B.pl + v]! * T (f.i (rd w (m * B.up + u)) * a)) fun a b => by
      simp only [mul_add, map_add, sum_add_distrib]) (by simp [tab]) (fun k z => ?_) _
    rw [tab, ofFn_get _ z, i_sum]
    refine sum_congr rfl fun u y => ?_
    have : (f.tpow (rd w (m * B.up + u)) f.s).size = f.s := (iter_get ..).1
    rw [GF.i_mul, map_get _ _ (by simpa using y), getElem!_pos (Array.range _) _ (by simpa using y), Array.getElem_range, map_get _ _ (by omega), hT, GF.i_tpow _ z, mul_comm (f.x ^ k)]
theorem syms_ok [DecidableEq P] (hi : sn.Injective) (hn : B.nu = gsz ua) (hu : B.nu / B.up * B.up = B.nu ∧ B.up * B.pl ≤ K.s) (ho : ∀ h : ℕ, B.so[h]! ≤ B.mm * B.C * 200)
    {t : Grid ua → f.K} (ht : ∀ i, f.i (rd w (num ua i)) = t i) (U : ℕ → ℕ → f.K)
    (hr : ∀ k < B.mm * B.C, ∀ j < 1600, f.i (rd (r.getD k #[]) j) = U (k * 2) j + U (k * 2 + 1) j) (p : P) : K.i (rd (syms f K B w r ph) (sn p)) =
    ∑ u : Fin K.s, K.i K.bs[u.1]! * T (∑ i, ∑ g : B.G with (if g.2.1 < 1600 then cl B sn K.s i (g.1 / 2) g.2 else none) = some (p, u), t i * U g.1 g.2) := by
  let c := fun n k j => k * 200 + j / 8 < B.so[n / B.up]! ∧ B.sb (n / B.up) + ((k * 200 + j / 8) / B.pl * 8 + j % 8) = sn p
  let b := fun n x => K.i K.bs[n % B.up * B.pl + x % B.pl]!
  have u0 : 0 < B.up := Nat.pos_of_ne_zero fun z => by
    have : ∀ l, 0 < gsz l := fun l => by induction l <;> simp [gsz, *]
    have := this ua; rw [z] at hu; omega
  have e1 : ∀ i k j y, ∑ u : Fin K.s, (if cl B sn K.s i k j = some (p, u) then K.i K.bs[u.1]! * y else 0) = if c (num ua i) k j then b (num ua i) (k * 200 + j / 8) * y else 0 := fun i k j y => by
    have l : num ua i % B.up * B.pl + (k * 200 + j / 8) % B.pl < K.s := by have := Nat.mod_lt (num ua i) u0; have := Nat.mod_lt (k * 200 + j / 8) hp; nlinarith
    unfold cl; dsimp only; split
    · next e =>
      rw [sum_eq_single ⟨_, l⟩ (fun u _ n => if_neg fun z => n (Prod.ext_iff.1 (Option.some.inj z)).2.symm) (by simp)]
      refine if_congr ⟨fun z => ⟨e.1, e.2.2.choose_spec.trans (congrArg sn (Prod.ext_iff.1 (Option.some.inj z)).1)⟩, fun z => ?_⟩ rfl rfl
      rw [hi (e.2.2.choose_spec.symm.trans z.2)]
    · next e => rw [if_neg fun z : c .. => e ⟨z.1, l, p, z.2⟩]; simp
  have e2 : ∀ i, ∑ g : B.G, ∑ u : Fin K.s, (if (if g.2.1 < 1600 then cl B sn K.s i (g.1 / 2) g.2 else none) = some (p, u) then K.i K.bs[u.1]! * T (t i * U g.1 g.2) else 0) =
      ∑ x ∈ range B.so[num ua i / B.up]!, ∑ e ∈ range 8, if B.sb (num ua i / B.up) + (x / B.pl * 8 + e) = sn p then
        b (num ua i) x * T (f.i (rd w (num ua i)) * f.i (rd (r.getD (x / 200) #[]) (x % 200 * 8 + e))) else 0 := fun i => by
    let F := fun h j => if c (num ua i) (h / 2) j then b (num ua i) (h / 2 * 200 + j / 8) * T (t i * U h j) else 0
    refine (Fintype.sum_prod_type _).trans (Eq.trans (b := ∑ h ∈ range (2 * (B.mm * B.C)), ∑ j ∈ range (200 * 8), F h j) (Eq.trans (sum_congr rfl fun h _ => ?_) (Finset.sum_range _).symm) ?_)
    · refine Eq.trans (sum_congr rfl fun j _ => ?_) ((Finset.sum_range (n := 3520) fun j => if j < 1600 then F h j else 0).symm.trans ?_)
      · split
        exacts [e1 .., by simp]
      · rw [← sum_filter]; exact sum_congr (Finset.ext fun j => by simp only [mem_filter, mem_range]; omega) fun _ _ => rfl
    rw [show range B.so[num ua i / B.up]! = {x ∈ range (B.mm * B.C * 200) | x < B.so[num ua i / B.up]!} from Finset.ext fun x => by
      have := ho (num ua i / B.up); simp only [mem_filter, mem_range]; omega, sum_filter, mul_comm 2, sum_mul_range _ 2, sum_mul_range _ 200]
    refine sum_congr rfl fun k y => ?_
    rw [sum_range_succ, sum_range_one, ← sum_add_distrib, sum_mul_range _ 8]
    refine sum_congr rfl fun o z => ?_
    have := mem_range.1 z
    rw [ite_sum_zero]
    refine sum_congr rfl fun e v => ?_
    have := mem_range.1 v
    simp only [F, c, ← ite_and, add_zero, show k * 2 / 2 = k by omega, show (k * 2 + 1) / 2 = k by omega, show (o * 8 + e) / 8 = o by omega, show (o * 8 + e) % 8 = e by omega,
      dm z, ht, hr k (mem_range.1 y) (o * 8 + e) (by omega), mul_add, map_add, ite_add_zero]
  simp only [map_sum, sum_filter, mul_sum, apply_ite T, map_zero, mul_ite, mul_zero]
  rw [sum_comm, sum_congr rfl fun i _ => sum_comm.trans (e2 i), sum_num ua fun n => ∑ x ∈ range B.so[n / B.up]!, ∑ e ∈ range 8, if B.sb (n / B.up) + (x / B.pl * 8 + e) = sn p then
    b n x * T (f.i (rd w n) * f.i (rd (r.getD (x / 200) #[]) (x % 200 * 8 + e))) else 0, ← hn, (syms_eq hp T hT ..).2]
  conv_rhs => rw [← hu.1, sum_mul_range]
  refine sum_congr rfl fun h _ => ?_
  simp only [ite_sum_zero]
  refine ((sum_congr rfl fun x _ => sum_comm).trans sum_comm).trans (sum_congr rfl fun u y => ?_)
  simp only [b, dm y]
end TerminalVerifier.KeccakLayerWeights
#print axioms TerminalVerifier.KeccakLayerWeights.syms_ok
