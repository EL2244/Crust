import Verifier.ProofLayers.TreeFollowingPrograms
import Verifier.ProofLayers.UniformCoinDecoding
import Verifier.ProofLayers.ExtensionLiftQuotients
import Verifier.LayerQueryBackend
/-! post + coins, frobenius, prods follow the trees of the last layer. -/
open Finset Module
set_option linter.deprecated false
namespace TerminalVerifier
open SampledLists SampledLists.Pt SampledLists.BuiltInstances SampledLists.TerminalLayers FieldLiftQuotients
open UniformProbability (Pr Pr_mono Pr_false)
variable {α β I : Type} {e0 : ℚ} {c : Ch} {H : I → Prop} {f : GF} [Fact (f.ok = true)]
/-- the n elements of a clear message; the n coins of a draw -/
def msg (f : GF) (n : ℕ) (b : ByteArray) : Msg := ⟨none, (Array.range n).map fun i => bitsF b (i * f.s) f.s⟩
def cns (f : GF) (n : ℕ) (y : Co) : Array F := (X.many n f.rnd y.xof).1
theorem cns_size (f n y) : (cns f n y).size = n := many_size ..
/-- last layer, λ large enough, coins of f uniform -/
structure Last (e0 : ℚ) (c : Ch) (f : GF) : Prop where
  last : c.ly + 1 = c.par.ly.size
  lam : 1 / 2 ^ c.par.g.i "lam" ≤ e0
  bal : ∀ n ≤ 9999, ∀ p, Pr (fun y => p fun i : Fin n => f.i (cns f n y)[i.1]!) ≤ Pr p
theorem i_vadd (v : Val) (n b j co fr) : f.i (v.add f (msg f n b) j co fr).c = f.i v.c + f.i co * f.i (f.frob (msg f n b).e[j]! fr) := by
  rw [GF.i_frob]; simp only [Val.add, msg, GF.i_add, GF.i_mul]; split <;> simp [*, GF.i_frob]
theorem i_vadd0 (v : Val) (n b j co) : f.i (v.add f (msg f n b) j co).c = f.i v.c + f.i co * f.i (msg f n b).e[j]! := by simp [i_vadd, GF.i_frob]
theorem card_le (nu : ℕ) : (nu : ℚ) / Fintype.card f.K ≤ 16 / 15 * nu / 2 ^ f.s := by
  rw [card_KK]; push_cast; gcongr; linarith [Nat.cast_nonneg (α := ℚ) nu]
variable (L : Last e0 c f)
include L
/-- n clear elements, then m coins read by d -/
theorem Ref.post {n m nu : ℕ} {C fin cl kind} {k : (Fin n → f.K) → C → Pt α} {g : I → Msg → Array F → M β} {R} (hm : m ≤ 9999) (d : (Fin m → f.K) ≃ C)
    (h : ∀ b y, Ref e0 c H (fun i => g i (msg f n b) (cns f m y)) (k (fun j => f.i (msg f n b).e[j.1]!) (d fun j => f.i (cns f m y)[j.1]!)) R) :
    Ref e0 c H (fun i => post n f.s cl >>= fun u => coins kind f nu m >>= g i u) (.round (nu / Fintype.card f.K) _ C fin k) R := by
  simp only [coins, bind_assoc, pure_bind]
  exact .chalF _ (fun _ y => some (d fun j => f.i (cns f m y)[j.1]!)) (fun _ => H) (fun b _ => msg f n b) L.lam (card_le nu)
    (fun _ p => by simpa using (L.bal m hm fun x => p (d x)).trans (Pr_equiv d p).le)
    (fun _ _ _ _ _ x r => (post_r (c := c.at _) L.last r).imp_right (.imp fun _ u => ⟨.inl u.1, x, u.2⟩)) nofun (by rintro b y _ ⟨⟩; exact h b y)
/-- no message, m coins -/
theorem Ref.draw {m nu : ℕ} {C fin kind} {k : Unit → C → Pt α} {g : I → Array F → M β} {R} (hm : m ≤ 9999) (d : (Fin m → f.K) ≃ C)
    (h : ∀ y, Ref e0 c H (fun i => g i (cns f m y)) (k () (d fun j => f.i (cns f m y)[j.1]!)) R) :
    Ref e0 c H (fun i => coins kind f nu m >>= g i) (.round (nu / Fintype.card f.K) _ C fin k) R := by
  simp only [coins, bind_assoc, pure_bind]
  exact .chalF (q := fun _ => pure ()) (f := fun i _ x => g i (X.many m f.rnd x).1) (fun _ => ()) (fun _ y => some (d fun j => f.i (cns f m y)[j.1]!)) (fun _ => H) (fun _ _ => ()) L.lam
    (card_le nu) (fun _ p => by simpa using (L.bal m hm fun x => p (d x)).trans (Pr_equiv d p).le)
    (fun _ _ _ _ _ x r => ⟨r.pure.2.1, _, .inr ⟨rfl, r.pure.1⟩, x, rfl⟩) nofun (by rintro b y _ ⟨⟩; exact h y)
theorem fgo_ref {kind} : ∀ l T {w} {v : I → Val}, Steps 1 T l → (∀ s ∈ l, s.1 ≤ 9999) → (∀ i, H i → f.i (v i).c = w) →
    Ref e0 c H (fun i => fgo kind f l (v i)) (desc (frobeniusEquiv f.K 2) l w) fun _ r o => (∀ n < T, f.i r.1[n]! = o.1 n) ∧ f.i r.2.1.c = o.2
  | [], _, _, _, rfl, _, h => .ret fun i x => ⟨fun n e => by obtain rfl : n = 0 := by omega
                                                             exact GF.i_one, h i x⟩
  | s :: t, T, w, v, ⟨a, b⟩, z, h => by
    rw [TerminalLayers.desc, ← Nat.cast_one (R := ℚ)]
    refine .post L (z s (.head _)) (.refl _) fun m y => .bind (fgo_ref t _ b (fun s e => z s (.tail _ e)) fun i x => ?_) fun o => .ret fun j x => ⟨fun n e => ?_, x.2.2⟩
    · refine (fold_sum (fun v : Val => f.i v.c) _ _ _ _ fun j _ r => by rw [i_vadd, i_vadd0, GF.i_neg, add_assoc]).trans ?_
      rw [h i x, Finset.sum_range]
      simp [CharTwo.sub_eq_add, add_comm]
    · have p : 0 < s.2 := Nat.pos_of_ne_zero fun e => by simp [e] at a; omega
      have q : n / s.2 < s.1 + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      dsimp only
      rw [ofFn_get _ (by omega), GF.i_mul, GF.i_neg, x.2.1 _ (Nat.mod_lt _ p), ← show (⟨_, q⟩ : Fin _).1 = n / s.2 from rfl, ext_val]
      generalize (⟨_, q⟩ : Fin _) = u
      cases u using Fin.cases <;> simp [getElem!_def, Array.getElem?_append]
theorem frobenius_ref {U} [Fintype U] [DecidableEq U] (B : FB f.K U) (hB : B.fr = frobeniusEquiv f.K 2) {kind ar w} (hs : B.hs = steps ar 1 64 0 f.s) (h9 : ∀ s ∈ B.hs, s.1 ≤ 9999) {v : I → Val}
    (h : ∀ i, H i → f.i (v i).c = w) : Ref e0 c H (fun i => frobenius kind f ar (v i)) (desc B.fr B.hs w) fun _ r o =>
      (∀ a, f.i (Map.build r.1 a) = B.ph o.1 (f.i a)) ∧ f.i r.2.1.c = o.2 := by
  have z := GF.sz (f := f)
  have := B.steps
  rw [rank_KK, hs] at this
  rw [hB, hs]
  refine .need (.tail (fgo_ref L _ f.s this (hs ▸ h9) fun i x => h i x.1) fun o => .ret fun j x => ⟨fun u => ?_, x.2.2⟩)
  refine GF.map_lin GF.i_zero GF.i_add (AddMonoidHom.mk' (B.ph o.1) fun a b => by simp [FB.ph, mul_add, sum_add_distrib]) Array.size_ofFn (fun e y => ?_) u
  rw [ofFn_get _ y, GF.i_dot, AddMonoidHom.mk'_apply, FB.ph, rank_KK, hB]
  refine sum_congr rfl fun n p => ?_
  have p := mem_range.1 p
  rw [Nat.zero_add, x.2.1 n p, ofFn_get _ p, GF.i_FB' (t := f.neg n) y (Nat.mod_lt _ (by omega)), ← GF.i_pow2 y, ← GF.i_neg, GF.i_frob, GF.neg, Nat.mod_mod]
theorem pgo_ref {m} (hm : m ≤ 9999) : ∀ l T {w} {v : I → Val}, Steps m T l → (∀ i, H i → f.i (v i).c = w) →
    Ref e0 c H (fun i => pgo f m l (v i)) (TerminalLayers.prods m l w) fun _ r o => (∀ n < T, f.i r.1[n]! = o.1 n ∧ f.i r.2.1[n]! = o.2.1 n) ∧ f.i r.2.2.1 = o.2.2.1 ∧ f.i r.2.2.2.c = o.2.2.2
  | [], _, _, _, rfl, h => by
    rw [TerminalLayers.prods, ← Nat.cast_one (R := ℚ)]
    refine .post L hm (.refl _) fun b y => .ret fun i x => ⟨fun n e => by simp [TerminalLayers.ext, e], GF.i_one, ?_⟩
    refine (fold_sum (fun v : Val => f.i v.c) _ _ _ _ fun j _ r => by rw [i_vadd0]).trans ?_
    rw [h i x, Finset.sum_range]; rfl
  | s :: t, T, w, v, ⟨a, b⟩, h => by
    refine .post L (by omega) (.funUnique _ _) fun g y => .bind (pgo_ref hm t _ b fun i x => ?_) fun o => .ret fun j x => ⟨fun n e => ?_, ?_, x.2.2.2⟩
    · refine (fold_sum (fun v : Val => f.i v.c) _ _ _ _ fun j _ r => by rw [i_vadd0]).trans ?_
      rw [Val.scale, GF.i_mul, h i x, Finset.sum_range, GF.i_pows _ (by omega), mul_comm]
      exact congrArg _ (sum_congr rfl fun j _ => by rw [GF.i_pows _ (by split <;> omega)]; rfl)
    · have p : 0 < s.2 := Nat.pos_of_ne_zero fun e => by simp [e] at a; omega
      have q : n / s.2 < s.1 + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have := x.2.1 _ (Nat.mod_lt n p)
      dsimp only
      rw [pmap_get _ (by omega), pmap_get _ (by omega), GF.i_mul, GF.i_mul, this.1, this.2, GF.i_pows _ (by omega), GF.i_pows _ ((Nat.sub_le ..).trans_lt (by omega))]
      exact ⟨rfl, rfl⟩
    · rw [GF.i_mul, x.2.2.1, GF.i_pows _ (by omega)]; rfl
theorem prods_ref {pa tail ns m l w} (hl : l = steps pa tail 64 0 ns) (e : m = l.foldl (fun _ s => s.2) ns) (hm : m ≤ 9999) (hs : Steps m ns l) {v : I → Val}
    (h : ∀ i, H i → f.i (v i).c = w) : Ref e0 c H (fun i => prods f pa tail ns (v i)) (TerminalLayers.prods m l w) fun _ r o => o.2.2.1 ≠ 0 ∧
      (∀ n < ns, f.i r.1[n]! = o.1 n / o.2.2.1 ∧ f.i r.2.1[n]! = o.2.1 n / o.2.2.1) ∧ f.i r.2.2.c = o.2.2.2 / o.2.2.1 := by
  subst hl e
  refine .need (.tail (pgo_ref L hm _ ns hs fun i x => h i x.1) fun o => .need (.ret fun j ⟨⟨_, x⟩, y⟩ => ⟨fun z => ?_, fun n e => ?_, ?_⟩))
  · simpa [x.2.1, z] using congrArg f.i (of_decide_eq_true y)
  · simp only [pmap_get _ e, GF.i_mul, GF.i_inv, x.1 n e, x.2.1, div_eq_inv_mul, and_self]
  · simp [Val.scale, x.2, div_eq_mul_inv]
end TerminalVerifier
#print axioms TerminalVerifier.frobenius_ref
#print axioms TerminalVerifier.prods_ref
