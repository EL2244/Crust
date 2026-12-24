import CommitFirst.DumpFrontInstance
/-! The front on symbols (cells 2(c + mu j), +1 in symbol (i; c, j)); the executable checker's bit orders; operands_affine. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits LayoutChecks Finset SampledLists SampledLists.Pt SampledLists.MaskedFront SampledLists.FlatSoundness
variable {E : Type} [Field E] [Fintype E] [Algebra (ZMod 2) E] {hc k RD m n : ℕ}
def mk64 (f : ℕ → Bool) : K := (BitVec.ofBoolListLE ((List.range 64).map f)).cast (by simp)
lemma mk64_bit (f) {z} (h : z < 64) : (mk64 f).getLsbD z = f z := by
  rw [mk64, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some]
/-- cell 1024 col + row read off the bits β of the symbols -/
def celOf (β : Fin RD × Fin m × Fin n → Fin 128 → ZMod 2) (j : ℕ) : K :=
  if h : j % 1024 < RD ∧ j / 2048 % m < m ∧ j / 2048 / m < n then
    mk64 fun z => β (⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2⟩) (Fin.ofNat 128 (64 * (j / 1024 % 2) + z)) = 1 else 0#64
/-- weight of bit u of symbol p: A'(i) tau(col) ee(z) -/
def Ws (N : Nu hc) (o : Out E (Fin RD) (Fin 64) hc) (p : Fin RD × Fin m × Fin n) (u : Fin 128) : E :=
  o.Ap p.1 * atN N (ten tw o.xc) (2 * (m * p.2.2 + p.2.1) + u / 64) * o.ee (Fin.ofNat 64 u)
lemma tv_sym {B : DB} (a : Ax E B.d.NI hc) (h1 : 2 * (m * n) ≤ 2 ^ hc) (h2 : B.d.RD ≤ 1024) (β) (o) :
    Out.tv o (a.bit (celOf β)) = ∑ p : Fin B.d.RD × Fin m × Fin n, ∑ u, Ws a.nC o p u * algebraMap (ZMod 2) E (β p u) := by
  rw [Out.tv, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have := i.2
  let F := fun c => ∑ z : Fin 64, o.Ap i * atN a.nC (ten tw o.xc) c * o.ee z * tE ((celOf β (1024 * c + i)).getLsbD z)
  refine Eq.trans (sum_congr rfl fun c _ => by simp only [F, atN_N]; rfl) ((sumN a.nC F).trans ?_)
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le h1
  rw [e, sum_range_add, sum_eq_zero (s := range d) fun c _ => sum_eq_zero fun z _ => by
    rw [celOf, dif_neg fun h => by
      have := (Nat.div_lt_iff_lt_mul (by omega)).1 h.2.2
      rw [mul_comm n] at this; omega]
    simp [tE], add_zero, sum_blk, sum_blk, Fintype.sum_prod_type_right, Finset.sum_range]
  refine sum_congr rfl fun j _ => (Finset.sum_range _).trans (sum_congr rfl fun c _ => ?_)
  rw [Finset.sum_range, ← Fintype.sum_prod_type', ← (finProdFinEquiv (m := 2) (n := 64)).sum_comp]
  refine sum_congr rfl fun ⟨g, z⟩ _ => ?_
  have := g.2; have := z.2; have hm := c.2
  have e0 : (1024 * (2 * (m * j + c) + g) + i : ℕ) / 2048 = m * j + c := by omega
  have e1 : (m * j + c : ℕ) % m = c := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have e2 : (m * j + c : ℕ) / m = j := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm, add_zero]
  have e3 : (1024 * (2 * (m * j + c) + g) + i : ℕ) % 1024 = i := by omega
  have e4 : (1024 * (2 * (m * j + c) + g) + i : ℕ) / 1024 % 2 = g := by omega
  have e5 : ((finProdFinEquiv (g, z) : Fin (2 * 64)) : ℕ) = z + 64 * g := rfl
  have t : ∀ y : ZMod 2, (tE (decide (y = 1)) : E) = algebraMap (ZMod 2) E y := fun y => by
    fin_cases y; exacts [(map_zero _).symm, (map_one _).symm]
  simp only [celOf, e0, e1, e2, e3, e4, i.2, c.2, j.2, and_self, dif_pos, mk64_bit _ z.2, Ws, e5, t, Fin.eta]
  congr 3
  · congr 1; omega
  · exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
  · exact Fin.ext (by rw [e5]; simp only [Fin.val_ofNat]; omega)

/-- **Soundness, in the back half's terms.** -/
theorem front_sym {b B lk r0} (a : Ax E B.d.NI hc) (h1 : 2 * (m * n) ≤ 2 ^ hc) (w : wfF B (2 * (m * n)) r0 = true)
    (g : gwF b B.d = true) (hl : lkOk B lk = true) (x : ℕ → K) (β : Fin B.d.RD × Fin m × Fin n → Fin 128 → ZMod 2) :
    let R := RelF b B (2 * (m * n)) (vOf (2 * (m * n)) lk (celOf β)) x
    let tv := fun o => ∑ p, ∑ u, Ws a.nC o p u * algebraMap (ZMod 2) E (β p u)
    Holds (fun o => ¬ R → o.ok → o.v ≠ tv o) (a.fr b (2 * (m * n)) lk x).run ∧
    (R → Wins (fun o => o.ok → o.v = tv o) (a.fr b (2 * (m * n)) lk x).run) := by
  have h2 : B.d.RD ≤ 1024 := by
    simp only [wfF, Bool.and_eq_true, decide_eq_true_eq] at w
    exact w.1.1.1.1.1.1.1.1.1.2.1
  have := front_dump a w g hl x (celOf β) fun j h => dif_neg fun z => by
    have := (Nat.div_lt_iff_lt_mul (by omega)).1 z.2.2
    rw [mul_comm n] at this; omega
  simp only [tv_sym a h1 h2] at this
  exact ⟨this.1, this.2.1⟩

/-! The executable checker's orders: E rounds, kap and forms low bit first; H rounds top bit first; coin i = lane i % 8 of step i / 8 -/
lemma tb_bij : Function.Bijective fun (i : Fin (2 ^ k)) (b : Fin k) => i.1.testBit b :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j e => Fin.ext (Nat.eq_of_testBit_eq fun b => by
    by_cases h : b < k
    · exact congrFun e ⟨b, h⟩
    · have := Nat.pow_le_pow_right two_pos (not_lt.1 h)
      rw [Nat.testBit_lt_two_pow (i.2.trans_le this), Nat.testBit_lt_two_pow (j.2.trans_le this)]), by simp⟩
noncomputable def nLo (k : ℕ) : Nu k := (Equiv.ofBijective _ tb_bij).symm
noncomputable def nHi (k : ℕ) : Nu k := (Equiv.arrowCongr Fin.revPerm (.refl _)).trans (nLo k)
lemma at_lo (w : E → Bool → E) (x : Fin k → E) (i) :
    atN (nLo k) (ten w x) i = if i < 2 ^ k then ∏ b, w (x b) (i.testBit b) else 0 := by
  unfold atN; split_ifs <;> rfl
lemma at_hi (w : E → Bool → E) (x : Fin k → E) (i) :
    atN (nHi k) (ten w x) i = if i < 2 ^ k then ∏ b, w (x b) (i.testBit b.rev) else 0 := by
  unfold atN; split_ifs <;> rfl
def nmN {l : ℕ} : Nm l 8 → ℕ
  | .inl (.inl b) => b
  | .inl (.inr j) => l + j
  | .inr c => l + 8 + c.toNat
def nmE (l : ℕ) : Nm l 8 ↪ Fin ((l + 9) / 8 + 1) × Fin 8 :=
  ⟨fun i => (⟨nmN i / 8, by rcases i with (b | j) | _ | _ <;> simp only [nmN, Bool.toNat_true, Bool.toNat_false] <;> omega⟩,
    ⟨nmN i % 8, by omega⟩), fun i j e => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at e
    rcases i with (b | i) | _ | _ <;> rcases j with (c | j) | _ | _ <;>
      simp only [nmN, Bool.toNat_true, Bool.toNat_false, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at e ⊢ <;> omega⟩
noncomputable def axV (l hc : ℕ) (bX : ℕ → E) (ind : LinearIndependent (ZMod 2) fun z : Fin 64 => bX z) (th : E)
    (hth : th ^ 64 = th ^ 4 + th ^ 3 + th + 1) : Ax E l hc :=
  ⟨nLo l, nLo 8, nHi 12, nLo 2, nHi 8, nHi hc, _, nmE l, bX, ind, th, hth⟩

/-! operands_affine -/
/-- f is an E-affine form of the bits of the cells -/
def Aff (f : (ℕ → K) → E) : Prop := ∃ (c : E) (L : List (ℕ × (ℕ → E))), ∀ cel, f cel = c + (L.map fun e => dotB e.2 (cel e.1)).sum
/-- **operands_affine.**  Every operand of every position (bit rows, gates of o, glue entries at any eta) and every public form is affine in the
bits of the cells; rows are sums of A B + C (rowF, GlN, start). -/
theorem operands_affine {b B Cn lk r0} (w : wfF B Cn r0 = true) (g : gwF b B.d = true) {th : E} (hth : th ^ 64 = th ^ 4 + th ^ 3 + th + 1) (η : E) :
    (∀ k < 3, ∀ I, ∀ p < 12288, Aff fun cel => tab b B Cn th η (vOf Cn lk cel) k I p) ∧
    ∀ i < 4, Aff fun cel => io th (lcv (vOf Cn lk cel) (G B.d 3 i 0)).c0 := by
  have key : ∀ (eq wf wa wb wc : ℕ → E) n, (∀ I, n ≤ I → eq I = 0) → (∀ i, 4 ≤ i → wf i = 0) → Aff fun cel =>
      ∑ I ∈ range n, eq I * ∑ p ∈ range 12288, (wa p * tab b B Cn th η (vOf Cn lk cel) 0 I p + wb p * tab b B Cn th η (vOf Cn lk cel) 1 I p +
      wc p * tab b B Cn th η (vOf Cn lk cel) 2 I p) + ∑ i ∈ range 4, wf i * io th (lcv (vOf Cn lk cel) (G B.d 3 i 0)).c0 :=
    fun eq wf wa wb wc n he hf => ⟨_, List.map (fun e : ℕ × ℕ × E => (e.2.1, fun z => e.2.2 * wN b B (pullA b B wa wb wc) (th ^ ·) e.1 z)) _, fun cel => by
      refine (transp b lk cel th η (wf_of B Cn w) e2 hth eq wf he hf (gw_of b B g).1 wa wb wc).trans ((add_right_comm _ _ _).trans ?_)
      rw [List.map_map]
      refine congrArg _ (congrArg _ (List.map_congr_left fun e _ => ?_))
      simp only [Function.comp, dotB_eq, mul_sum, mul_assoc]⟩
  let δ := fun (i j : ℕ) => if i = j then (1 : E) else 0
  refine ⟨fun k hk I p hp => ?_, fun i h => ?_⟩
  · convert key (δ I) 0 (δ k 0 • δ p) (δ k 1 • δ p) (δ k 2 • δ p) (I + 1) (fun _ _ => if_neg (by omega)) fun _ _ => rfl using 2
    interval_cases k <;> simp [δ, hp]
  · convert key 0 (δ i) 0 0 0 0 (fun _ _ => rfl) fun _ _ => if_neg (by omega) using 2
    simp [δ, h]
end CommitFirst
#print axioms CommitFirst.front_sym
#print axioms CommitFirst.axV
#print axioms CommitFirst.operands_affine
