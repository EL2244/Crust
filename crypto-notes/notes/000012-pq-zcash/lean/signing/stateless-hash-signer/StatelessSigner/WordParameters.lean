import StatelessSigner.WordSigner
/-! The parameters of the ledger's signer meet the hypotheses and digits of RandFnBound. -/
open Finset BigOperators Classical
set_option exponentiation.threshold 600
namespace HashSigs.WordVerifier
open TowerField Leaf ChainSigSet LedgerRules.ChainCircuits
def dgEquiv : Dg ≃ (K × K) × K × K :=
  ⟨fun x => ((x.a, x.b), x.c, x.d), fun x => ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
noncomputable instance : Fintype K := Fintype.ofEquiv _ BitVec.equivFin.toEquiv.symm
noncomputable instance : Fintype Dg := Fintype.ofEquiv _ dgEquiv.symm
theorem card_K : Fintype.card K = 2 ^ 64 := (Fintype.ofEquiv_card _).trans (Fintype.card_fin _)
theorem card_Dg : Fintype.card Dg = 2 ^ 256 := by
  rw [Fintype.card_congr dgEquiv]; simp only [Fintype.card_prod, card_K]; norm_num
theorem crd_K : crd K = 2 ^ 64 := by rw [crd, card_K]; norm_num
theorem crd_L : crd (L K) = 2 ^ 128 := by rw [crd, Fintype.card_prod, card_K]; norm_num
theorem crd_Dg : crd Dg = 2 ^ 256 := by rw [crd, card_Dg]; norm_num
abbrev Msg := {l : List (L K) // l.length ≤ 59}
def mk (l : List (L K)) : Msg := ⟨l.take 59, List.length_take_le _ _⟩
theorem kids_le (T) : (par.kids T).length ≤ 59 := by
  rcases T with _ | _ | ⟨l, _ | j, β⟩ | _ | ⟨I, i, _ | j, β⟩ | I <;> simp [Par.kids, Par.ends, par]
theorem lo_bal (x : L K) : pr (fun o : Dg => lo o = x) ≤ 1 / crd (L K) := by
  have := Bal.of_equiv dgEquiv (fun y => if y = x then 1 else 0)
  rw [ex_ind] at this
  refine le_of_eq (Eq.trans ?_ this)
  unfold pr; congr; funext o; congr
theorem fit : par.Fit mk where
  mk_inj T x y _ a b h := by
    have := kids_le T
    have h := congrArg Subtype.val h
    simp only [mk] at h
    rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h
  tr_bal := lo_bal
  dig_bal := lo_bal
theorem bits_inj {a b : List Bool} (l : a.length = b.length) (h : ofBits a = ofBits b) : a = b := by
  rw [← low_bits a, l, h, low_bits]
theorem bitsOf_inj {a b : K} (h : bitsOf a = bitsOf b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun i hi => List.map_inj_left.1 h i (List.mem_range.2 hi)
noncomputable def byte (D : Dg) (i : ℕ) : Fin 256 := ⟨par.lf D i, par.lf_lt D i⟩
noncomputable def split (D : Dg) : (K × (Fin 23 → Fin 256)) × Fin 256 := ((D.a, fun i => byte D i), byte D 23)
theorem split_inj : Function.Injective split := by
  intro x y h
  simp only [split, Prod.mk.injEq] at h
  have hb : ∀ i < 24, ((fb x).drop (8 * i)).take 8 = ((fb y).drop (8 * i)).take 8 := fun i hi => by
    refine bits_inj (by simp [fb_len]) (congrArg Fin.val (show byte x i = byte y i from ?_))
    by_cases g : i < 23
    · exact congrFun h.1.2 ⟨i, g⟩
    · obtain rfl : i = 23 := by omega
      exact h.2
  have : fb x = fb y := by
    refine List.ext_getElem? fun j => ?_
    by_cases g : j < 192
    · have := congrArg (·[j % 8]?) (hb (j / 8) (by omega))
      simpa only [List.getElem?_take, List.getElem?_drop, Nat.mod_lt j (show 8 > 0 by omega), if_true,
        Nat.div_add_mod] using this
    · rw [List.getElem?_eq_none (by rw [fb_len]; omega), List.getElem?_eq_none (by rw [fb_len]; omega)]
  simp only [fb, List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
  obtain ⟨a, b⟩ := List.append_inj this (by simp [bitsOf])
  obtain ⟨b, c⟩ := List.append_inj b (by simp [bitsOf])
  exact Leaf.D.ext h.1.1 (bitsOf_inj a) (bitsOf_inj b) (bitsOf_inj c)
theorem split_bal : Bal fun D => (split D).1 :=
  Bal.of_equiv (Equiv.ofBijective split ((Fintype.bijective_iff_injective_and_card _).2 ⟨split_inj, by
    simp only [card_Dg, Fintype.card_prod, card_K, Fintype.card_fun, Fintype.card_fin]; norm_num⟩))
theorem share_eq {Q} (L : Fin Q → Dg) : par.share L =
    pr fun D => ∀ i, ∃ j, (split (L j)).1.1 = (split D).1.1 ∧ (split (L j)).1.2 i = (split D).1.2 i := by
  unfold Par.share; congr 1; funext D; apply propext
  constructor
  · intro h i
    obtain ⟨j, a, b⟩ := h i i.2
    exact ⟨j, bitsOf_inj (bits_inj (by simp [bitsOf]) a), Fin.ext b⟩
  · intro h i hi
    obtain ⟨j, a, b⟩ := h ⟨i, hi⟩
    exact ⟨j, congrArg (fun x => ofBits (bitsOf x)) a, congrArg Fin.val b⟩
theorem digits (U : Type) [Fintype U] (hU : crd U ≤ 2 ^ 30) {Q} (hQ : Q = 2 ^ 64) :
    Par.eps1 U Dg Dg K Dg ≤ 1 / 2 ^ 192 ∧ par.eps2 U Q ≤ 1 / 2 ^ 127 + (2 : ℝ) ^ (-137.8 : ℝ) ∧
      Par.phi Dg U Dg Dg Dg = 5 * crd U ^ 2 / 2 ^ 257 := by
  have a : crd U / 2 ^ 256 ≤ 1 / 2 ^ 192 := by
    rw [div_le_iff₀ (by positivity)]; refine hU.trans (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp only [Par.eps1, crd_K, crd_Dg]
    exact max_le (by norm_num) (max_le a a)
  · refine le_trans (le_of_eq ?_) (Cover.eps2_digit hQ crd_K (by simp [crd]) _ split_bal U hU)
    simp only [Par.eps2, crd_L, crd_Dg, share_eq]
    rw [max_eq_left (max_le (by norm_num) (a.trans (by norm_num))), show (2 : ℝ) / 2 ^ 128 = 1 / 2 ^ 127 by norm_num]
  · simp only [Par.phi, crd_Dg]; ring
end HashSigs.WordVerifier
