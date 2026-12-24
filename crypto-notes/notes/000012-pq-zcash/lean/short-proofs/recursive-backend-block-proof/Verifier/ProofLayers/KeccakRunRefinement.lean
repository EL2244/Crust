import Verifier.ProofLayers.KeccakPullCorrectness
import Verifier.ProofLayers.LastLayerRounds
import Verifier.KeccakLayerSystem
/-! digits, layer, layers of KeccakLayerWeights follow TerminalLayers.digits, Ly.run, runs. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace TerminalVerifier.KeccakLayerWeights
open Finset SampledLists SampledLists.Pt SampledLists.BuiltInstances SampledLists.TerminalLayers FieldLiftQuotients
def num : (l : List ℕ) → Grid l → ℕ
  | [], _ => 0
  | a :: l, c => num l c.2 * (a + 1) + c.1
theorem num_lt : ∀ l c, num l c < gsz l
  | [], _ => one_pos
  | a :: l, c => by have := num_lt l c.2; have := c.1.2; simp only [num, gsz]; nlinarith
theorem sum_mul_range {M} [AddCommMonoid M] (F : ℕ → M) (b) : ∀ a, ∑ k ∈ range (a * b), F k = ∑ i ∈ range a, ∑ j ∈ range b, F (i * b + j)
  | 0 => by simp
  | a + 1 => by rw [add_one_mul, sum_range_add, sum_range_succ, sum_mul_range F b a]
theorem sum_num {M : Type} [AddCommMonoid M] : ∀ l (F : ℕ → M), ∑ c, F (num l c) = ∑ k ∈ range (gsz l), F k
  | [], F => (sum_nil _).trans (sum_range_one _).symm
  | a :: l, F => by
    rw [TerminalLayers.sum_cons, gsz, sum_mul_range, ← sum_num l fun i => ∑ j ∈ range (a + 1), F (i * (a + 1) + j)]
    exact sum_congr rfl fun c _ => (Finset.sum_range fun j => F (num l c * (a + 1) + j)).symm
variable {I : Type} {e0 : ℚ} {c : Ch} {H : I → Prop} {f : GF} [Fact (f.ok = true)]
theorem hom : Hom f f.i f.x fun j => f.i f.bs[j]! := ⟨GF.i_zero, GF.i_add, GF.i_mul, fun a _ _ => GF.i_tpow a, fun a _ => GF.i_dual a⟩
theorem i_sum (g) : ∀ n, f.i (sum n g) = ∑ j ∈ range n, f.i (g j)
  | 0 => GF.i_zero
  | n + 1 => by rw [sum, Nat.fold_succ, GF.i_add, sum_range_succ, ← i_sum g n]; rfl
variable {B : Sh} {ua : List ℕ} (hn : B.nu = gsz ua)
include hn in
theorem i_us (n g) : f.i (B.us n g) = ∑ i with n * B.nu + num ua i < B.N, f.i (g (num ua i)) := by
  rw [Sh.us, i_sum, sum_filter, sum_num ua fun u => if n * B.nu + u < B.N then f.i (g u) else 0, ← sum_filter, ← hn]
  exact sum_congr (Finset.ext fun u => by simp only [mem_filter, mem_range]; omega) fun _ _ => rfl
include hn in
theorem i_kst (d q) [DecidablePred q] {w S} {t : Grid ua → f.K} (h : ∀ i, f.i (rd w (num ua i)) = t i) :
    f.i (kst f B d q w S) = tv t (fun g : B.G => f.i (rd (S.getD g.1 #[]) g.2)) (B.kc (num ua) d q) := by
  rw [tv_kc hom B d _ t fun h => S.getD h #[], kst, i_sum, Finset.sum_range]
  simp only [apply_ite f.i, GF.i_mul, GF.i_zero, i_us hn, h, Option.isSome_iff_ne_none]
theorem getD_pmap {α} {n k} (g : ℕ → α) (hk : 0 < k) (z h) : (pmap n g k).getD h z = if h < n then g h else z := by
  rw [pmap_eq _ _ hk]; split <;> simp [*]
variable (L : Last e0 c f)
include L
theorem digits_ref {e} : ∀ ua (pd : ℕ → ℕ → f.K) s {v : I → Val}, (∀ i, H i → f.i (v i).c = s.1) → Ref e0 c H (fun i => digits f e ua (v i))
    (TerminalLayers.digits GF.pt e Unit ua (fun _ _ => 1) pd s ()) fun _ r o => (r.1.size = gsz ua ∧ ∀ u, f.i (rd r.1 (num ua u)) = o.1 u) ∧ f.i r.2.c = o.2.1.1
  | [], _, _, _, h => .ret fun i x => ⟨⟨rfl, fun _ => GF.i_one⟩, h i x⟩
  | a :: ua, pd, s, v, h => by
    refine .post L (by omega) ((Equiv.funUnique _ _).trans (Equiv.prodPUnit _).symm) fun g y => .bind (digits_ref ua _ _ fun i x => ?_) fun o =>
      .ret fun j x => ⟨⟨by simp [tab, gsz, x.2.1.1], fun u => ?_⟩, x.2.2⟩
    · refine (fold_sum (fun v : Val => f.i v.c) _ _ _ _ fun j _ r => by rw [i_vadd0]).trans ?_
      have z := GF.i_lag (f := f) (e * a) (cns f 1 y)[0]!
      rw [Val.scale, GF.i_mul, h i x, Finset.sum_range, dup, Prod.fst_add, Prod.fst_sum, mul_comm]
      refine congrArg₂ _ (congrArg (· * _) (z 0)) (sum_congr rfl fun t _ => congrArg (· * _) ?_)
      have := z t.succ
      have := z 0
      split <;> simp_all [CharTwo.sub_eq_add]
    · have := dm (j := num ua u.2) (mem_range.2 u.1.2)
      rw [rd_tab, x.2.1.1, cut_lt (n := gsz ua * (a + 1)) (num_lt (a :: ua) u), num, this.1, this.2, GF.i_mul, x.2.1.2, GF.i_lag]; rfl
/-- the checker's state is the tree's -/
def Sr (B : Sh) (s : Sg) (t : TerminalLayers.Sg f.K B.G ua) : Prop := (∀ u, f.i (rd s.1 (num ua u)) = t.1 u) ∧ (∀ h, Sup (s.2.1.getD h #[])) ∧
  (fun w : B.G => f.i (rd (s.2.1.getD w.1 #[]) w.2)) = t.2.1 ∧ f.i s.2.2.c = t.2.2
/-- the basis of the AND layers: left bits in the dual basis -/
structure Dual (p : LP) (D : FB f.K (Fin f.s)) : Prop where
  fr : D.fr = frobeniusEquiv f.K 2
  hs : D.hs = steps (p.v "fa") 1 64 0 f.s
  h9 : ∀ s ∈ D.hs, s.1 ≤ 9999
  e : D.e = fun b : Fin f.s => f.i f.bs[b.1]!
  es : D.es = fun b => f.x ^ b.1
variable (hs : 0 < B.s8 ∧ 8 * B.s8 ≤ f.s) {p : LP} (st : ∀ d, Steps (tl B p d) (B.nsy d) (ps B p d)) {D} (hD : Dual (f := f) p D)
include hn hD
theorem layer_ref (d t) (h9 : tl B p d ≤ 9999) {s : I → Sg} (h : ∀ i, H i → Sr B (s i) t) : Ref e0 c H (fun i => layer f B p ua d (s i)) ((B.lay hs (num ua) st d).run D GF.pt t)
    fun _ r o => ∃ t' ∈ o, Sr B r t' := by
  refine .bind (frobenius_ref L D hD.fr hD.hs hD.h9 fun i x => ?_) fun o1 => .bind (digits_ref L ua _ _ fun j x => x.2.2) fun o2 => .need ?_
  · rw [plus, GF.i_add, i_kst hn _ _ (h i x).1, (h i x).2.2.1, (h i x).2.2.2, CharTwo.sub_eq_add]; rfl
  have z : ∀ i (b : Array F), H i → (∀ u, f.i (rd b (num ua u)) = o2.1 u) → f.i (sum B.nu fun u => f.mul (rd b u) (rd (s i).1 u)) = ∑ u, o2.1 u * t.1 u := fun i b x y => by
    rw [i_sum, hn, ← sum_num]; simp only [GF.i_mul, y, (h i x).1]
  dsimp only
  split_ifs with e
  · exact .dead fun _ j _ _ _ x _ => by simpa [z _ _ x.1.1.1 x.1.2.1.2, e] using congrArg f.i (of_decide_eq_true x.2)
  refine .bind (prods_ref L rfl rfl h9 (st d) fun j x => ?_) fun o3 => .ret fun ⟨⟨⟨i, a⟩, b⟩, r⟩ ⟨⟨⟨⟨x, a1, _⟩, ⟨_, b1⟩, _⟩, _⟩, r0, r1, r2⟩ => ?_
  · rw [Val.scale, GF.i_mul, GF.i_inv, z _ _ x.1.1.1 x.1.2.1.2, x.1.2.2, div_eq_mul_inv]
  dsimp only at *
  let Φ : f.K →+ f.K := .mk' (fun a => (∑ u, o2.1 u * D.ph o1.1 (t.1 u * a)) / ∑ u, o2.1 u * t.1 u) fun a b => by
    simp only [FB.ph, mul_add, map_add, sum_add_distrib, add_div]
  generalize hE : (⟨_, r.1, r.2.1⟩ : Ly) = E
  have hΦ : ∀ y, f.i (E.phi y) = Φ (f.i y) := hE ▸ GF.map_lin GF.i_zero GF.i_add Φ (by simp [GF.tabm, tab]) fun k y => by
    rw [GF.tabm, map_get _ _ (by simpa [tab]), GF.i_mul, GF.i_inv, z _ _ x b1, tab, ofFn_get _ y, i_sum, hn, ← sum_num, ← div_eq_inv_mul]
    refine congrArg (· / _) (sum_congr rfl fun u _ => ?_)
    have : (f.tpow (rd (s i).1 (num ua u)) f.s).size = f.s := (iter_get ..).1
    rw [GF.i_mul, b1, map_get _ _ (by simpa using num_lt ua u), getElem!_pos (Array.range _) _ (by simpa using num_lt ua u), Array.getElem_range,
      map_get _ _ (by omega), a1, GF.i_tpow _ y, (h i x).1, mul_comm (f.x ^ k)]
  have k := pull_ok hom B hΦ d hs (num ua) st _ (h i x).2.1
  have k2 : (fun w : B.G => f.i (rd ((pmap (2 * (B.mm * B.C)) (fun h => pull f B E d h ((s i).2.1.getD h #[])) 48).getD w.1 #[]) w.2)) =
      nuW (B.lay hs (num ua) st d) D.e D.es (fun n => o3.1 n / o3.2.2.1) (fun n => o3.2.1 n / o3.2.2.1) Φ t.2.1 := by
    simp only [getD_pmap _ (show 0 < 48 by omega), Fin.is_lt, ite_true]
    rw [← k, (h i x).2.2.1, hD.e, hD.es, ← hE]
    exact congrArg (· + _) (sum_congr rfl fun n _ => by simp only [r1 n n.2])
  refine ⟨_, if_neg r0, b1, fun h' => ?_, k2, ?_⟩
  · rw [getD_pmap _ (by omega)]; split
    exacts [(pull_one hom B hΦ d _ ((h i x).2.1 _)).2, fun _ _ => rfl]
  · rw [plus, GF.i_add, i_kst hn _ _ b1, k2, r2, CharTwo.sub_eq_add]; rfl
omit H in
theorem layers_ref : ∀ d t {I : Type} {H : I → Prop} {s : I → Sg}, (∀ e ≤ d, tl B p e ≤ 9999) → (∀ i, H i → Sr B (s i) t) → Ref e0 c H (fun i => layers f B p ua d (s i))
    (runs D GF.pt (fun e => B.lay hs (num ua) st (e + 1)) d t) fun _ r o => ∃ t' ∈ o, Sr B r t'
  | 0, t, _, _, _, _, h => .ret fun i x => ⟨t, rfl, h i x⟩
  | d + 1, t, _, _, _, h9, h => .bind (layer_ref hn L hs st hD (d + 1) t (h9 _ le_rfl) h) fun
    | none => .dead fun _ _ _ _ _ x _ => by simpa using x.2
    | some t' => layers_ref d t' (fun e y => h9 e (by omega)) fun j x => by simpa using x.2
end TerminalVerifier.KeccakLayerWeights
#print axioms TerminalVerifier.KeccakLayerWeights.layers_ref
