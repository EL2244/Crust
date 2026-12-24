import PublicDataInstance
import GeneralJoin
import VerifierCalls
open Finset Polynomial
namespace AesProofSig
open AesBytes
variable {S : Type} [Field S] [Fintype S] [Algebra S LL]
/-- The points of the byte format lie in the symbol field. -/
theorem pts_S (hS : Fintype.card S = 2 ^ 16) (N) (hN : N ≤ 4096) :
    ∃ x : Fin N ↪ S, ∀ p, algebraMap S LL (x p) = algebraMap K LL (om be 12 p) := by
  have : ∀ p : Fin N, ∃ s, algebraMap S LL s = algebraMap K LL (om be 12 p) := fun p =>
    minpoly.natDegree_eq_one_iff.1 (Nat.dvd_one.1 ((deg_iff hS _ 1).2 (by rw [pow_one, ← map_pow, om16 _ _ le_rfl])))
  choose x hx using this
  exact ⟨⟨x, fun p p' h => points_inj N hN ((algebraMap K LL).injective (by rw [← hx, ← hx, h]))⟩, hx⟩
noncomputable def WS (S : Type) [Field S] : ℕ → S[X]
  | 0 => X
  | b + 1 => WS S b ^ 2 + WS S b
noncomputable def NS (S : Type) [Field S] : ℕ → ℕ → ℕ → S[X]
  | 0, _, _ => 1
  | k + 1, b, i => (if i % 2 = 1 then WS S b else 1) * NS S k (b + 1) (i / 2)
lemma WS_ok : ∀ b, (WS S b).degree = (2 ^ b : ℕ) ∧ (WS S b).Monic
  | 0 => by simp [WS, monic_X]
  | b + 1 => by
    have h : (WS S b ^ 2).degree = (2 ^ (b + 1) : ℕ) := by rw [degree_pow, (WS_ok b).1, pow_succ']; norm_cast
    have l : (WS S b).degree < (WS S b ^ 2).degree := by
      rw [h, (WS_ok b).1]; exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact ⟨by rw [WS, degree_add_eq_left_of_degree_lt l, h], ((WS_ok b).2.pow 2).add_of_left l⟩
lemma NS_mon : ∀ k b i, (NS S k b i).Monic
  | 0, _, _ => monic_one
  | k + 1, b, i => Monic.mul (by split_ifs; exacts [(WS_ok b).2, monic_one]) (NS_mon k _ _)
lemma NS_deg : ∀ k b i, i < 2 ^ k → (NS S k b i).degree = (2 ^ b * i : ℕ)
  | 0, _, i, h => by obtain rfl : i = 0 := by omega
                     simp [NS]
  | k + 1, b, i, h => by
    rw [NS, degree_mul, NS_deg k _ _ (by omega)]
    have e := Nat.div_add_mod i 2
    split_ifs with c
    · rw [(WS_ok _).1]; norm_cast; rw [c] at e; rw [pow_succ]; conv_rhs => rw [← e]
      ring
    · rw [degree_one, zero_add, pow_succ, mul_assoc, show 2 * (i / 2) = i by omega]
noncomputable def NN (S : Type) [Field S] (i : ℕ) := NS S i 0 i
lemma NN_deg (i) : (NN S i).degree = i := by simpa [NN] using NS_deg (S := S) i 0 i Nat.lt_two_pow_self
def exS {rows j r : ℕ} (rs : ℕ) (k : (Fin rows ⊕ Fin j) × Fin (r + 1)) : ℕ := rs * finSumFinEquiv k.1 + k.2
lemma exS_ok {rows j r rs : ℕ} (h : r < rs) : Function.Injective (exS (rows := rows) (j := j) (r := r) rs) ∧
    ∀ k, exS (rows := rows) (j := j) (r := r) rs k < rs * (rows + j) := by
  refine ⟨fun a b e => ?_, fun k => ?_⟩
  · have a2 : a.2.1 < rs := by omega
    have b2 : b.2.1 < rs := by omega
    have e1 := congrArg (· % rs) e
    simp only [exS, Nat.mul_add_mod, Nat.mod_eq_of_lt a2, Nat.mod_eq_of_lt b2] at e1
    simp only [exS, e1, add_left_inj] at e
    exact Prod.ext (finSumFinEquiv.injective (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) e))) (Fin.ext e1)
  · have := (finSumFinEquiv k.1).2
    have := Nat.mul_le_mul_left rs (Nat.succ_le_of_lt this)
    have := k.2.2
    simp only [exS, Nat.mul_succ] at *; omega
/-- Public data for tb = 0 and 1 with the points, bases and places of the byte format. -/
theorem pubR (hS : Fintype.card S = 2 ^ 16) (N l m' j e rows d : ℕ) (hN : N ≤ 4096) (h1 : 1 ≤ m') (h4 : m' ≤ 4) (hj : j * (e + 1) = m' * 8) (hr : 55 ≤ rows * m') (q) :
    ∃ (pb : PubR S LL (Fin N) (Fin 4) Unit Empty (Fin rows) (Fin j) (Fin m') 2 5 3), ∃ cell ix, CompR pb cell ix q ∧ pb.n1 = 2 ∧ pb.n2 = 4 ∧
      pb.e = e ∧ pb.d = d ∧ Function.Injective pb.x ∧ Function.Injective pb.hp ∧ (∀ b, (minpoly S (pb.z b)).natDegree = 8) ∧
      (∀ p, algebraMap S LL (pb.x p) = algebraMap K LL (om be 12 p)) ∧ ∀ i, pb.xs i = NN S ((e + 1) * i) := by
  obtain ⟨x, hx⟩ := pts_S hS N hN
  obtain ⟨pb, cell, c, -, -, -, -, a1, a2, a3, -, a5, a6, a7, a8, -⟩ := instance_residue hS N l m' j e rows x (fun i => NN S ((e + 1) * i))
    (fun _ => NN_deg _) rfl h1 h4 hj hr q
  exact ⟨{pb with d := d}, cell, _, ⟨c.1, c.2, c.3, c.4, c.5⟩, a1, a2, a3, rfl, a5 ▸ x.injective, a7, fun b => (a8 b).2.2, fun p => a5 ▸ hx p, a6⟩
/-- tail_list_test and tail_unique_fit apply, for tb = 0 and 1 and with lists: exponents rs q + t, multipliers N_t. -/
example (hS : Fintype.card S = 2 ^ 16) (q : ℕ → B) : True := by
  have nd : ∀ i, (NN S i).natDegree = i := fun i => natDegree_eq_of_degree_eq_some (NN_deg i)
  obtain ⟨pb, cell, ix, c, a1, a2, a3, a4, a5, a6, a7, -⟩ := pubR hS 1024 26 2 4 3 28 45 (by omega) (by omega) (by omega) rfl (by omega) q
  have := fun col cb => tail_list_test 1024 10 16 4 3 4 0 26 6 1 (.refl _) (by decide) pb cell ix q c a1 a2 a3 a4 a5 a6 (fun b => by rw [a7]; omega) (fun _ => True)
    (fun t => NN S t) (fun _ => NS_mon _ _ _) (fun _ => nd _) (exS 4) (exS_ok (by omega)).1 (exS_ok (by omega)).2 univ id col cb
    (fun p => card_le_one.2 fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  obtain ⟨pb, cell, ix, c, a1, a2, a3, a4, a5, a6, a7, -⟩ := pubR hS 4096 18 2 4 3 28 36 (by omega) (by omega) (by omega) rfl (by omega) q
  have := tail_list_test (Vn := Fin 4096) 4096 12 16 4 3 4 0 18 4 0 (.refl _) (by decide) pb cell ix q c a1 a2 a3 a4 a5 a6 (fun b => by rw [a7]; omega) (fun _ => True)
    (fun t => NN S t) (fun _ => NS_mon _ _ _) (fun _ => nd _) (exS 4) (exS_ok (by omega)).1 (exS_ok (by omega)).2
  obtain ⟨pb, cell, ix, c, a1, a2, a3, a4, a5, a6, a7, -⟩ := pubR hS 2048 23 2 4 3 28 42 (by omega) (by omega) (by omega) rfl (by omega) q
  have := tail_list_test (Vn := Fin 2048 × Fin 64) 2048 11 16 4 6 8 6 23 1 1 (.refl _) (by decide) pb cell ix q c a1 a2 a3 a4 a5 a6 (fun b => by rw [a7]; omega) (fun _ => True)
    (fun t => NN S t) (fun _ => NS_mon _ _ _) (fun _ => nd _) (exS 8) (exS_ok (by omega)).1 (exS_ok (by omega)).2
  obtain ⟨pb, cell, ix, c, a1, a2, a3, a4, a5, a6, a7, -⟩ := pubR hS 1024 21 1 8 0 55 29 (by omega) (by omega) (by omega) rfl (by omega) q
  have := tail_unique_fit hS 1024 10 8 8 20 21 5 6 1 _ (.refl _) (by decide) pb cell ix q c a1 a2 a3 a4 a5 a6 (fun _ => True) finSumFinEquiv
  obtain ⟨pb, cell, ix, c, a1, a2, a3, a4, a5, a6, a7, -⟩ := pubR hS 4096 16 1 4 1 55 24 (by omega) (by omega) (by omega) rfl (by omega) q
  have := tail_unique_fit hS 4096 12 8 4 24 16 0 2 0 _ (.refl _) (by decide) pb cell ix q c a1 a2 a3 a4 a5 a6 (fun _ => True) finSumFinEquiv
  trivial
/-- The event of rbrM is inhabited: honest columns, all but the queried ones erased. -/
theorem eventM {P Rw Ks α Y Q : Type} [Fintype P] [DecidableEq P] [Fintype Y] [Fintype Rw] [DecidableEq Rw] [Fintype Ks] [DecidableEq Ks] [Fintype α]
    [Fintype Q] [AddCommGroup Q] {l : ℕ} (pb : PubR S LL P (Fin 4) Unit Y Rw Ks α 2 5 3) (z : pb.LayR l Q) (f) (rel : pb.Rel (z.tbl f)) (hh : Function.Injective pb.hp)
    (J0 : Fin l ↪ P) (r) (Bm : Fin (r + 1) → S[X]) (hd : ∀ j, (Bm j).natDegree ≤ r) (ex) {Cj : Type} [Fintype Cj] (J : Cj → Finset P) (good c) (g : good c)
    (hc : (J c).card ≤ l) (Qq gs) : ∃ Dom col cb tl, Acc ((pb.protoM J good id col r Bm ex Dom cb fun f R =>
      ¬ pb.Ext id col r Qq (pb.passM id col r Bm ex Dom cb f R)).gr gs) tl := by
  let mk : (Fin (pb.d + r + 1) → LL) →ₗ[LL] LL[X] := (degreeLT LL _).subtype.comp (degreeLTEquiv LL _).symm.toLinearMap
  refine ⟨J c, _, _, _, (z.joinM r Bm hd ex mk.toAddMonoidHom (fun R i => R.coeff i) (fun c => ?_) (fun W h => ?_) ⟨0, 0, 0, 0, 0, 0, 0, 0, J0⟩ hh (by simp)
    ((((0, f), 0), 0), 0) rel J good c (J c) _ g subset_rfl _ rfl ?_).gr gs⟩
  · exact natDegree_le_of_degree_le (by
      have := mem_degreeLT.1 ((degreeLTEquiv LL _).symm c).2
      exact Order.le_of_lt_succ (this.trans_le (by rfl)))
  · exact congrArg Subtype.val
      ((degreeLTEquiv LL _).symm_apply_apply ⟨W, mem_degreeLT.2 (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le h))⟩)
  · rintro ⟨⟨T, h1, -, h2⟩, -⟩
    have := card_le_card (h1.trans (@filter_subset _ _ (_) _))
    have := z.fp_deg; omega
end AesProofSig
#print axioms AesProofSig.pubR
#print axioms AesProofSig.eventM
