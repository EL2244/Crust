import Aes256Permutation
import ResidueTailSoundness
import TwistedFormSplit
import FormatWeights
/-! The shown-key instance in the second form: 16 bytes an element, seven descents, its parameter sets. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
attribute [local irreducible] fcl xin linInv wL frob wd

noncomputable instance : Algebra B LL := eL.toAlgebra
noncomputable def pk16 : (Fin 16 → B) →ₗ[B] LL where
  toFun f := pack16 (ext f)
  map_add' f g := by
    have : ∀ i, ext (f + g) i = ext f i + ext g i := fun i => by unfold ext; split_ifs <;> simp
    simp only [pack16_eq, this, map_add, mul_add, sum_add_distrib]; ring
  map_smul' c f := by
    have : ∀ i, ext (c • f) i = c * ext f i := fun i => by unfold ext; split_ifs <;> simp
    simp only [pack16_eq, this, map_mul, RingHom.id_apply]
    simp only [Algebra.smul_def, mul_add, mul_sum]
    exact congrArg₂ _ (sum_congr rfl fun _ _ => mul_left_comm _ _ _) (sum_congr rfl fun _ _ => by
      show _ = eL c * _; ring)
theorem pk16_bij : Function.Bijective pk16 := (Fintype.bijective_iff_injective_and_card _).2
  ⟨(injective_iff_map_eq_zero _).2 fun f h => funext fun i => by simpa [ext] using (pack16_zero _).1 h i i.2,
    by rw [card_L, Fintype.card_fun, card_B]; simp⟩
noncomputable def un16 : LL ≃ₗ[B] (Fin 16 → B) := (LinearEquiv.ofBijective _ pk16_bij).symm
lemma byte16 (j : Fin 16) : ∃ c : ℕ → LL, ∀ y, eL (un16 y j) = ∑ k ∈ range 16, c k * y ^ 2 ^ (8 * k) := by
  have r : Module.finrank B LL = 16 := by simpa using un16.finrank_eq
  obtain ⟨c, hc⟩ := tw_exists (F := B) (S := LL) (frob ^ 8) (fun x => by rw [frob_pow, card_B]; rfl)
    ((Algebra.linearMap B LL).comp ((LinearMap.proj j).comp un16.toLinearMap))
  refine ⟨c, fun y => (hc y).trans ?_⟩
  simp only [r, ← pow_mul, frob_pow, Algebra.algebraMap_self, RingHom.id_apply]

variable {S P ι Y Rw Ks α Vn : Type} [Field S] [Fintype S] [Algebra S LL] [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι]
  [Fintype Y] [Fintype Rw] [Fintype Ks] [Fintype α] {a m : ℕ}
noncomputable def wire16 (cell : ℕ → Rw × α) (t : Rw × α → LL) (u : ℕ) : B := un16 (t (cell (u / 16))) ⟨u % 16, by omega⟩
structure CompR (pb : PubR S LL P ι Unit Y Rw Ks α a m 3) (cell : ℕ → Rw × α) (ix : Cube a → Cube m → ι → ℕ) (q : ℕ → B) : Prop where
  onto : ∀ u < 480, ∃ t b h, ix t b h = u
  A : ∀ i b h t, pb.ew t (pb.A i b h) = if ix i b h < 480 then eL (xin q (wire16 cell t) (ix i b h)) else 0
  B : ∀ i b h t, pb.ev t (pb.B i b h) = if ix i b h < 480 then
    eL (linInv (wire16 cell t (ix i b h)) ^ 128) + wL * eL (linInv (wire16 cell t (ix i b h)) ^ 2) else 0
  C : ∀ i b h t, pb.ev t (pb.C i b h) = if ix i b h < 480 then
    eL (xin q (wire16 cell t) (ix i b h) ^ 128) + wL * eL (linInv (wire16 cell t (ix i b h))) else 0
  Lin : ∀ t, pb.ew t (pb.Lin ()) = pack16 (fcl q (wire16 cell t))
theorem relR_iff {pb : PubR S LL P ι Unit Y Rw Ks α a m 3} {cell ix q} (h : CompR pb cell ix q) (t) :
    pb.Rel t ↔ Sat q (wire16 cell t) := by
  have gl : ∀ x v : B, eL x * (eL (linInv v ^ 128) + wL * eL (linInv v ^ 2)) = eL (x ^ 128) + wL * eL (linInv v) ↔
    v + β 0x63 = sb x := fun x v => by unfold wL; exact gate_L x v
  unfold PubR.Rel Sat
  refine and_congr ⟨fun g u hu => ?_, fun g t b i => ?_⟩ ⟨fun g => ?_, fun g _ => ?_⟩
  · obtain ⟨t, b, i, rfl⟩ := h.onto u hu
    have := g t b i
    rw [h.A, h.B, h.C, if_pos hu, if_pos hu, if_pos hu] at this
    exact (gl _ _).1 this
  · rw [h.A, h.B, h.C]
    split_ifs with hu
    · exact (gl _ _).2 (g _ hu)
    · simp
  · exact (pack16_zero _).1 ((h.Lin t).symm.trans (g ()))
  · exact (h.Lin t).trans ((pack16_zero _).2 g)
lemma pk_of_sat {q v : ℕ → B} (h : Sat q v) : ∀ i < 32, pk (key q v) i = q i := fun i hi => by
  have := sat_key q v h
  unfold pk
  split_ifs with c
  · exact (this i c).1
  · rw [(this (i - 16) (by omega)).2, show 16 + (i - 16) = i by omega]
lemma tupleJ {N hb l n : ℕ} (e : Fin N ↪ Fin (2 ^ hb)) (extra : (Fin l → Fin (2 ^ hb)) → Prop) (A : Finset (Fin N)) (hA : A.card ≤ n) :
    pr (fun c : Fin l → Fin (2 ^ hb) => (Function.Injective c ∧ (∀ i, ∃ p, e p = c i) ∧ extra c) ∧
      (univ.filter fun p => ∃ i, e p = c i) ⊆ A) ≤ (n.descFactorial l : ℚ) / (Fintype.card (Fin (2 ^ hb)) : ℚ) ^ l :=
  (pr_mono fun c h => ⟨h.1.1, fun i => by
    obtain ⟨p, hp⟩ := h.1.2.1 i
    exact mem_map.2 ⟨p, h.2 (mem_filter.2 ⟨mem_univ _, i, hp⟩), hp⟩⟩).trans (pr_tuple l _ (A.map e) (by simpa using hA))

/-- Parameter sets (N, hb, k, j, r, rs, sh, l, g, tb) with the list test; rows = ceil(55/(k/8)). -/
theorem tail_list_test (N hb k j r rs sh l g tb : ℕ) (e : Fin N ↪ Fin (2 ^ hb))
    (set : (N, hb, k, j, r, rs, sh, l, g, tb) ∈ [(1024, 10, 16, 4, 3, 4, 0, 26, 6, 1), (3584, 12, 16, 4, 3, 4, 0, 18, 5, 1),
      (2048, 11, 16, 4, 6, 8, 6, 23, 1, 1), (4096, 12, 16, 4, 3, 4, 0, 18, 4, 0)])
    (pb : PubR S LL (Fin N) (Fin 4) Unit Y Rw Ks α 2 5 3) (cell ix q) (hc : CompR pb cell ix q) (h1 : pb.n1 = 2) (h2 : pb.n2 = 4)
    (h3 : pb.e = k / j - 1) (h4 : pb.d = k + l + (k / j - 1) - 1 + tb) (hx : Function.Injective pb.x) (hh : Function.Injective pb.hp)
    (hz : ∀ b, r < (minpoly S (pb.z b)).natDegree) (extra : (Fin l → Fin (2 ^ hb)) → Prop)
    (Bm : Fin (r + 1) → S[X]) (hm : ∀ j, (Bm j).Monic) (hd : ∀ j, (Bm j).natDegree = j)
    (ex : (Rw ⊕ Ks) × Fin (r + 1) → ℕ) (he : Function.Injective ex) (hn : ∀ i, ex i < rs * ((54 + k / 8) / (k / 8) + j))
    (Dom : Finset Vn) (pl : Vn → Fin N) (col : Vn → Rw ⊕ Ks → S) (cb : Vn → LL) (hv : ∀ p, (Dom.filter (pl · = p)).card ≤ 2 ^ sh) :
    Doomed ((pb.protoM (fun c : Fin l → Fin (2 ^ hb) => univ.filter fun p => ∃ i, e p = c i)
      (fun c => Function.Injective c ∧ (∀ i, ∃ p, e p = c i) ∧ extra c) pl col r Bm ex Dom cb fun f R =>
        ¬ pb.Ext pl col r (fun t => ∀ i < 32, pk (key q (wire16 cell t)) i = q i) (pb.passM pl col r Bm ex Dom cb f R)).gr
      [0, 3, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, g]) (List.replicate 18 (1 / 2 ^ 128)) := by
  refine Doomed.mono _ _ _ ?_ (Doomed.gr _ _ _ ?_ (pb.rbrM _ _ pl col r Bm ex Dom cb (2 ^ sh) _ (tupleJ e extra) hx hh (by simp)
    hz hm hd he hn hv _ fun f R hE x => hE ⟨x.1, fun T a b c => ⟨(x.2 T a b c).1, fun D G fit => pk_of_sat ((relR_iff hc _).1 ((x.2 T a b c).2 D G fit))⟩⟩))
  · simp only [PubR.midErrs, PubR.backErrs, h1, h2, h3, h4, card_L, Fintype.card_fin]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at set
    rcases set with s | s | s | s <;> obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := s <;>
      rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  · simp [PubR.midErrs, PubR.backErrs, h1, h2]
/-- Parameter sets (N, hb, k, j, eta, l, g1, g, tb) with the unique-fit test. -/
theorem tail_unique_fit (hS : Fintype.card S = 2 ^ 16) (N hb k j η l g1 g tb n : ℕ) (e : Fin N ↪ Fin (2 ^ hb))
    (set : (N, hb, k, j, η, l, g1, g, tb) ∈ [(1024, 10, 8, 8, 20, 21, 5, 6, 1), (4096, 12, 8, 4, 24, 16, 0, 2, 0)])
    (pb : PubR S LL (Fin N) (Fin 4) Unit Y Rw Ks α 2 5 3) (cell ix q) (hc : CompR pb cell ix q) (h1 : pb.n1 = 2) (h2 : pb.n2 = 4)
    (h3 : pb.e = k / j - 1) (h4 : pb.d = k + l + (k / j - 1) - 1 + tb) (hx : Function.Injective pb.x) (hh : Function.Injective pb.hp)
    (extra : (Fin l → Fin (2 ^ hb)) → Prop) (σ : Rw ⊕ Ks ≃ Fin n) (D col) (mask : Fin N → Fin η → S) :
    Doomed ((pb.protoP (fun c : Fin l → Fin (2 ^ hb) => univ.filter fun p => ∃ i, e p = c i)
      (fun c => Function.Injective c ∧ (∀ i, ∃ p, e p = c i) ∧ extra c) σ D col mask fun G R =>
        ¬ ∀ i < 32, pk (key q (wire16 cell (pb.el 1 fun w => extr pb.x D col mask G R (σ w)))) i = q i).gr
      [g1, 3, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, g]) (List.replicate 18 (1 / 2 ^ 128)) := by
  refine Doomed.mono _ _ _ ?_ (Doomed.gr _ _ _ ?_ (pb.rbrP _ _ σ (tupleJ e extra) hx hh (by simp) D col mask _
    fun G R hE x => hE (pk_of_sat ((relR_iff hc _).1 x))))
  · simp only [PubR.midErrs, PubR.backErrs, h1, h2, h3, h4, card_L, hS, Fintype.card_fin]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at set
    rcases set with s | s <;> obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := s <;>
      rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  · simp [PubR.midErrs, PubR.backErrs, h1, h2]

/-- The parameter set of the hidden-key circuit: the numbers only (43 + 4 rows, nz = 7, at most four slices); the conclusion is the
relation on forms, as that circuit is not typed. -/
theorem tail_hidden_key {X : Type} [Fintype X] [DecidableEq X] (N hb r sh l g tb : ℕ) (e : Fin N ↪ Fin (2 ^ hb))
    (set : (N, hb, r, sh, l, g, tb) = (4096, 12, 4, 0, 19, 6, 1))
    (pb : PubR S LL (Fin N) (Fin 4) X Y Rw Ks α 2 7 3) (h1 : pb.n1 = 2) (h2 : pb.n2 = 4)
    (h3 : pb.e = 5) (h4 : pb.d = 24 + l + 4 + tb) (hx : Function.Injective pb.x) (hh : Function.Injective pb.hp)
    (hz : ∀ b, r < (minpoly S (pb.z b)).natDegree) (extra : (Fin l → Fin (2 ^ hb)) → Prop)
    (Bm : Fin (r + 1) → S[X]) (hm : ∀ j, (Bm j).Monic) (hd : ∀ j, (Bm j).natDegree = j)
    (ex : (Rw ⊕ Ks) × Fin (r + 1) → ℕ) (he : Function.Injective ex) (hn : ∀ i, ex i < 8 * 47)
    (Dom : Finset Vn) (pl : Vn → Fin N) (col : Vn → Rw ⊕ Ks → S) (cb : Vn → LL) (hv : ∀ p, (Dom.filter (pl · = p)).card ≤ 2 ^ sh) :
    Doomed ((pb.protoM (fun c : Fin l → Fin (2 ^ hb) => univ.filter fun p => ∃ i, e p = c i)
      (fun c => Function.Injective c ∧ (∀ i, ∃ p, e p = c i) ∧ extra c) pl col r Bm ex Dom cb fun f R =>
        ¬ pb.Ext pl col r pb.Rel (pb.passM pl col r Bm ex Dom cb f R)).gr
      [0, 4, 3, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, g]) (List.replicate 20 (1 / 2 ^ 128)) := by
  refine Doomed.mono _ _ _ ?_ (Doomed.gr _ _ _ ?_ (pb.rbrM _ _ pl col r Bm ex Dom cb (2 ^ sh) _ (tupleJ e extra) hx hh (by simp)
    hz hm hd he hn hv _ fun _ _ => id))
  · simp only [PubR.midErrs, PubR.backErrs, h1, h2, h3, h4, card_L, Fintype.card_fin]
    simp only [Prod.mk.injEq] at set
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := set
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  · simp [PubR.midErrs, PubR.backErrs, h1, h2]

attribute [local irreducible] eL pack16 un16
/-- Forms that evaluate to the gates and read wire cells only. -/
lemma reps16 {T U : Type} [Fintype U] {Wc : Set U} (sy : T → U → LL) (cl : ℕ → U) (hc : ∀ W, cl W ∈ Wc)
    (v : T → ℕ → B) (hv : ∀ t u, v t u = un16 (sy t (cl (u / 16))) ⟨u % 16, by omega⟩) (q : ℕ → B) :
    (∀ u, RepS Wc sy (frob ^ 2 ^ 3) 4 fun t => eL (xin q (v t) u)) ∧
    (∀ u, RepS Wc sy frob 7 fun t => eL (linInv (v t u) ^ 128) + wL * eL (linInv (v t u) ^ 2)) ∧
    (∀ u, RepS Wc sy frob 7 fun t => eL (xin q (v t) u ^ 128) + wL * eL (linInv (v t u))) ∧
    RepS Wc sy (frob ^ 2 ^ 3) 4 fun t => pack16 (fcl q (v t)) := by
  choose c hcf using byte16
  have w : ∀ t u i, eL (v t u) ^ 2 ^ i = ∑ k ∈ range 16,
      c ⟨u % 16, by omega⟩ k ^ 2 ^ i * sy t (cl (u / 16)) ^ 2 ^ (8 * k + i) := fun t u i => by
    rw [hv, hcf, sum_pow_char_pow]
    simp only [mul_pow, pow_add, pow_mul _ (2 ^ _)]
  have hi : ∀ f, Aff f → ∀ i, RepS Wc sy frob 7 fun t => eL (f (v t) ^ 2 ^ i) := by
    intro f hf i
    induction hf with
    | const c => exact .const _
    | wire u =>
      have : ∀ b : AesBytes.B, b ^ 2 ^ i = b ^ 2 ^ (i % 8) := fun b => by
        conv_lhs => rw [← Nat.div_add_mod i 8, pow_add, pow_mul, pow8]
      simp only [this, map_pow, w]
      refine .sum _ fun k hk => .mul _ ?_
      simp only [← frob_pow]
      exact .atom _ _ (hc _) (by have := mem_range.1 hk; omega)
    | add _ _ a b => simp only [add_pow_char_pow, map_add]; exact a.add b
    | mul c _ a => simp only [mul_pow, map_mul]; exact a.mul _
  have lo : ∀ f, Aff f → RepS Wc sy (frob ^ 2 ^ 3) 4 fun t => eL (f (v t)) := by
    intro f hf
    induction hf with
    | const c => exact .const _
    | wire u =>
      have := fun t => w t u 0
      simp only [pow_zero, pow_one, add_zero] at this
      simp only [this]
      refine .sum _ fun k hk => .mul _ ?_
      have := RepS.atom (sy := sy) (ψ := frob ^ 2 ^ 3) (n := 4) _ k (hc (u / 16)) (mem_range.1 hk)
      simpa only [← pow_mul, frob_pow, show 2 ^ 3 = 8 from rfl] using this
    | add _ _ a b => simp only [map_add]; exact a.add b
    | mul c _ a => simp only [map_mul]; exact a.mul _
  have li : ∀ u i, RepS Wc sy frob 7 fun t => eL (linInv (v t u) ^ 2 ^ i) := fun u i => by
    simp only [linInv, sum_pow_char_pow, mul_pow, map_sum, map_mul, ← pow_mul, ← pow_add]
    exact .sum _ fun j _ => .mul _ (hi _ (.wire u) _)
  have hB := fun u => (li u 7).add ((li u 1).mul wL)
  have hC := fun u => (hi _ (aff_xin q u) 7).add ((li u 0).mul wL)
  simp only [pow_zero, pow_one, show 2 ^ 7 = 128 from rfl] at hB hC
  refine ⟨fun u => lo _ (aff_xin q u), hB, hC, ?_⟩
  simp only [pack16_eq]
  have r1 := RepS.sum univ fun (j : Fin 8) _ => (lo _ (aff_fcl q j)).mul (algebraMap K LL (θ ^ j.1))
  have r2 := RepS.sum univ fun (j : Fin 8) _ => (lo _ (aff_fcl q (8 + j))).mul (algebraMap K LL (θ ^ j.1))
  exact r1.add (r2.mul _)
attribute [local irreducible] evF in
theorem compR_ex (pb : PubR S LL P ι Unit Y Rw Ks α a m 3) (cell ix) (onto : ∀ u < 480, ∃ t b h, ix t b h = u) (q : ℕ → B)
    (h0 : pb.φ = frob) (h1 : pb.n1 = 2) (h2 : pb.n2 = 4) :
    ∃ A B' C Lin, CompR { pb with A := A, B := B', C := C, Lin := Lin } cell ix q ∧
      ∀ i b h, (A i b h).1 ∈ supp (Set.range fun W => Sum.inl (cell W)) ∧ (B' i b h).1 ∈ supp (Set.range fun W => Sum.inl (cell W)) ∧
        (C i b h).1 ∈ supp (Set.range fun W => Sum.inl (cell W)) ∧ (Lin ()).1 ∈ supp (Set.range fun W => Sum.inl (cell W)) := by
  obtain ⟨rA, rB, rC, Li, sL, hL⟩ := reps16 (Wc := Set.range fun W => Sum.inl (cell W)) (fun t => Sum.elim t pb.pubv)
    (fun W => .inl (cell W)) (fun W => ⟨W, rfl⟩) (wire16 cell) (fun _ _ => rfl) q
  choose A sA hA using fun t b h => (rA (ix t b h)).ite (ix t b h < 480)
  choose B' sB hB using fun t b h => (rB (ix t b h)).ite (ix t b h < 480)
  choose C sC hC using fun t b h => (rC (ix t b h)).ite (ix t b h < 480)
  have pw : frob ^ 2 ^ 3 = (frob ^ 2 ^ 2) ^ 2 := by rw [← pow_mul]; rfl
  rw [pw] at hA hL
  refine ⟨A, B', C, fun _ => Li, ⟨onto, ?_, ?_, ?_, ?_⟩, fun i b h => ⟨sA i b h, sB i b h, sC i b h, sL⟩⟩ <;>
    simp only [PubR.ev, PubR.ew, h0, h1, h2]
  exacts [hA, hB, hC, hL]

/-! The places Z + om(2a). -/
lemma Z64 : AdjoinRoot.root fL ^ 2 ^ 64 = AdjoinRoot.root fL + 1 := by
  have h : algebraMap K LL θ ^ 64 + algebraMap K LL θ ^ 4 + algebraMap K LL θ ^ 3 + algebraMap K LL θ + 1 = 0 := by
    simpa using congrArg (algebraMap K LL) hθ
  have a : aeval (AdjoinRoot.root fL) fL = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have e : ∀ t : LL, aeval t fL = t ^ 2 + t + algebraMap K LL θ ^ 61 := fun t => by
    rw [show (aeval t : K[X] → LL) fL = aeval t (X ^ 2 + X + C (θ ^ 61) : K[X]) from rfl]
    simp only [map_add, map_pow, aeval_X, aeval_C]
  have := io_trw _ h 64 (2 ^ 61) (AdjoinRoot.root fL) (by rw [io_pow _ 61 2]; exact CharTwo.add_eq_zero.1 (e _ ▸ a))
  rw [show trw 64 (2 ^ 61) = 1 by decide +kernel, io_one _ 63] at this
  linear_combination -this - CharTwo.add_self_eq_zero (AdjoinRoot.root fL)
lemma deg_iff (hS : Fintype.card S = 2 ^ 16) (z : LL) (n) : (minpoly S z).natDegree ∣ n ↔ z ^ (2 ^ 16) ^ n = z := by
  rw [(minpoly.irreducible (IsIntegral.of_finite S z)).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, minpoly.dvd_iff,
    Nat.card_eq_fintype_card, hS, map_sub, map_pow, aeval_X, sub_eq_zero]
theorem places (hS : Fintype.card S = 2 ^ 16) (c : K) :
    (minpoly S (AdjoinRoot.root fL + algebraMap K LL c)).natDegree = 8 ∧ ∀ c' : K, (c + c') ^ 2 ^ 16 = c + c' →
      minpoly S (AdjoinRoot.root fL + algebraMap K LL c) = minpoly S (AdjoinRoot.root fL + algebraMap K LL c') →
      c' = c ∨ c' = c + 1 := by
  set z := AdjoinRoot.root fL + algebraMap K LL c with hz
  have z4 : z ^ (2 ^ 16) ^ 4 = z + 1 := by
    rw [← pow_mul, hz, add_pow_char_pow, Z64, ← map_pow, show 16 * 4 = 64 from rfl, ← card_K, FiniteField.pow_card]; ring
  have d8 : (minpoly S z).natDegree = 8 := by
    have a := (deg_iff hS z 8).2 (by rw [← pow_mul, show 16 * 8 = 128 from rfl, ← card_L, FiniteField.pow_card])
    have b : ¬ (minpoly S z).natDegree ∣ 4 := fun h => by have := (deg_iff hS z 4).1 h; rw [z4] at this; simp at this
    obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).1 a
    rw [e] at b ⊢; interval_cases i <;> simp_all
  refine ⟨d8, fun c' hc h => ?_⟩
  obtain ⟨σ, hσ⟩ := IsConjRoot.exists_algEquiv (show IsConjRoot S _ z from h.symm)
  have : CharP S 2 := (algebraMap S LL).charP (algebraMap S LL).injective 2
  obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow S 2 LL σ
  rw [Nat.card_eq_fintype_card, hS] at hi
  have t2 : (2 : LL) = 0 := CharTwo.two_eq_zero
  have fx : ∀ n, (c + c') ^ (2 ^ 16) ^ n = c + c' := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, hc]
  have s1 : σ z = z + algebraMap K LL (c + c') := by rw [hσ, hz, map_add]; linear_combination (-algebraMap K LL c) * t2
  have s2 : z ^ (2 ^ 16) ^ (i + i) = z := by
    rw [pow_add, pow_mul, ← hi, ← hi, s1, map_add, s1, hi (algebraMap K LL _), ← map_pow, fx]
    linear_combination (algebraMap K LL (c + c')) * t2
  obtain ⟨n, rfl⟩ : 4 ∣ i := by have := (deg_iff hS z _).2 s2; rw [d8] at this; omega
  have alt : ∀ n, z ^ (2 ^ 16) ^ (4 * n) = z ∨ z ^ (2 ^ 16) ^ (4 * n) = z + 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, pow_add, pow_mul z]
      rcases ih with e | e <;> rw [e]
      · exact .inr z4
      · left; rw [← pow_mul 2, add_pow_char_pow, pow_mul 2, z4, one_pow]; linear_combination t2
  have k2 : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [hi] at s1
  rcases alt n with e | e <;> rw [e] at s1
  · left; have : c + c' = 0 := (algebraMap K LL).injective (by rw [map_zero]; linear_combination -s1)
    linear_combination this - c * k2
  · right; have : c + c' = 1 := (algebraMap K LL).injective (by rw [map_one]; linear_combination -s1)
    linear_combination this - c * k2
end AesProofSig
#print axioms AesProofSig.tail_list_test
#print axioms AesProofSig.tail_unique_fit
#print axioms AesProofSig.tail_hidden_key
#print axioms AesProofSig.compR_ex
#print axioms AesProofSig.places
