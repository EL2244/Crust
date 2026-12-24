import FormatWeights
/-! The shown-key instance with the byte format's own forms: one public row (pub, 1, ..), no constants in the forms. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
attribute [local irreducible] eL linInv pack16 wL frob unpack wd

abbrev US := Rows (Fin 14) Unit (Fin 2) × Cube 3
def wbS (u : ℕ) : US × Fin 8 := ((.inl (.inl (cellS (u / 8)).1), (cellS (u / 8)).2), ⟨u % 8, by omega⟩)
def qbS (i : ℕ) : US × Fin 8 := ((.inl (.inr ()), bits (i / 8 % 4)), ⟨i % 8, by omega⟩)
noncomputable def byt (tw : US → K) (b : US × Fin 8) : B := unpack (tw b.1) b.2
/-- f(q, v) is byte-linear in the wire bytes, the public bytes and the byte 1 of public word 4. -/
def LinBytes (f : (ℕ → B) → (ℕ → B) → B) : Prop := ∃ c : US × Fin 8 → B, (∀ b, b.1 ∉ WcS Unit → c b = 0) ∧
  ∀ tw, tw (.inl (.inr ()), bits 4) = 1 → ∑ b, c b * byt tw b = f (fun i => byt tw (qbS i)) fun u => byt tw (wbS u)
lemma up (b) : unpack (pack b) = b := by unfold unpack; exact (Equiv.ofBijective _ pack_bij).symm_apply_apply b
lemma LinBytes.add {f g} (hf : LinBytes f) (hg : LinBytes g) : LinBytes fun q v => f q v + g q v :=
  let ⟨a, sa, ha⟩ := hf; let ⟨b, sb, hb⟩ := hg
  ⟨a + b, fun x h => by simp [sa x h, sb x h], fun t h => by simp only [Pi.add_apply, add_mul, sum_add_distrib, ha t h, hb t h]⟩
lemma LinBytes.mul (c) {f} (hf : LinBytes f) : LinBytes fun q v => c * f q v :=
  let ⟨a, sa, ha⟩ := hf
  ⟨fun b => c * a b, fun x h => by simp [sa x h], fun t h => by simp only [mul_assoc, ← mul_sum, ha t h]⟩
lemma LinBytes.one (b0 : US × Fin 8) (h0 : b0.1 ∈ WcS Unit) (c : B) {f : (ℕ → B) → (ℕ → B) → B}
    (h : ∀ tw, tw (.inl (.inr ()), bits 4) = 1 → c * byt tw b0 = f (fun i => byt tw (qbS i)) fun u => byt tw (wbS u)) :
    LinBytes f := ⟨fun b => if b = b0 then c else 0, fun x hx => if_neg fun e : x = b0 => hx (e ▸ h0), fun t ht => by
      simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, h t ht]⟩
lemma LinBytes.wire (u) : LinBytes fun _ v => v u := .one (wbS u) (cellS_ok _) 1 fun _ _ => one_mul _
lemma LinBytes.pub (i) : LinBytes fun q _ => q i := .one (qbS i) trivial 1 fun _ _ => one_mul _
lemma LinBytes.const (c) : LinBytes fun _ _ => c := .one ((.inl (.inr ()), bits 4), 0) trivial c fun t ht => by
  have : pack (Pi.single 0 1) = 1 := by rw [pack, sum_eq_single 0 (fun j _ h => by simp [h]) (by simp)]; simp
  rw [byt, ht, ← this, up]; simp
lemma LinBytes.ite (p : Prop) [Decidable p] {f g} (hf : LinBytes f) (hg : LinBytes g) : LinBytes fun q v => if p then f q v else g q v := by
  split_ifs <;> assumption
lemma l_so (u) : LinBytes fun _ v => so v u := (LinBytes.wire u).add (.const _)
lemma l_Tk (r j) : LinBytes fun _ v => Tk v r j := (l_so _).add (.const _)
lemma l_rkO : ∀ k i, LinBytes fun _ v => rkO v k i
  | 0, _ => .wire _
  | k + 1, _ => ((((l_Tk _ _).add (l_rkO k _)).add (.ite _ (l_rkO k _) (.const _))).add
      (.ite _ (l_rkO k _) (.const _))).add (.ite _ (l_rkO k _) (.const _))
lemma l_rkE : ∀ k i, LinBytes fun q v => rkE q v k i
  | 0, _ => (LinBytes.pub _).add (l_so _)
  | k + 1, _ => (l_rkE k _).add (.ite _ (l_Tk _ _) (l_rkE k _))
lemma l_rk (r i) : LinBytes fun q v => rk q v r i := by
  unfold rk; split_ifs; exacts [l_rkE _ _, l_rkO _ _]
lemma l_xs (b r i) : LinBytes fun q v => xs q v b r i :=
  .ite _ ((LinBytes.const _).add (l_rk _ _)) ((((((l_so _).mul _).add ((l_so _).mul _)).add (l_so _)).add
    (l_so _)).add (l_rk _ _))
lemma l_xin (u) : LinBytes fun q v => xin q v u :=
  .ite _ (l_xs _ _ _) (.ite _ (l_xs _ _ _) (.ite _ (l_rk _ _) (.ite _ (l_xs _ _ _) (.ite _ (l_xs _ _ _) (.const _)))))
lemma l_fcl (i) : LinBytes fun q v => fcl q v i := (((LinBytes.wire _).add (.wire _)).add (.pub _)).add (.pub _)

lemma sat_congr {q q' v : ℕ → B} (h : ∀ i < 32, q i = q' i) (s : Sat q v) : Sat q' v := by
  have e : ∀ k, ∀ i < 16, rkE q v k i = rkE q' v k i := fun k => by
    induction k with
    | zero => intro i hi; simp only [rkE, h i (by omega)]
    | succ k ih => intro i hi; simp only [rkE, ih i hi, ih (i - 4) (by omega)]
  have r : ∀ r, ∀ i < 16, rk q v r i = rk q' v r i := fun r i hi => by unfold rk; split_ifs; exacts [e _ i hi, rfl]
  have x : ∀ b r, ∀ i < 16, xs q v b r i = xs q' v b r i := fun b r' i hi => by simp only [xs, r _ i hi]
  refine ⟨fun u hu => (s.1 u hu).trans (congrArg sb ?_), fun i hi => ?_⟩
  · unfold xin
    split_ifs
    exacts [x _ _ _ (by omega), x _ _ _ (by omega), r _ _ (kin_lt _ _ (by omega)), x _ _ _ (by omega), x _ _ _ (by omega), rfl]
  · have := s.2 i hi
    rwa [fcl, h i (by omega), h (16 + i) (by omega)] at this

def ixS (u : Cube 2 × Cube 5 × Fin 4) : ℕ := 128 * num u.1 + 4 * num u.2.1 + u.2.2
noncomputable def lvS (u : Cube 2 × Cube 5 × Fin 4) : LL := if ixS u < 480 then 1 else 0
def twS (pw : Cube 3 → K) (t : Fin 14 ⊕ Bool × Fin 2 → Cube 3 → K) (u : US) : K :=
  Sum.elim (Sum.elim (fun r => t (.inl r)) fun _ => pw) (fun bi => t (.inr bi)) u.1 u.2
lemma syG_tw (pw t) : syG (fun (_ : Unit) j => algebraMap K LL (pw j)) t = fun u => algebraMap K LL (twS pw t u) := by
  funext ⟨w, j⟩; rcases w with (w | w) | w <;> rfl

end AesProofSig
