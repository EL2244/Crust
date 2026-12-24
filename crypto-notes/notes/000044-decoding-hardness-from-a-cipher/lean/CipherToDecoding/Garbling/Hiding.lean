import CipherToDecoding.Garbling.Columns
import CipherToDecoding.Reduction.Steps

/-!
# The columns look uniform to someone who knows the solution

Step 5 of Proposition 13.1, for a fixed key, a fixed text and fixed active pads. The inactive pads make the columns of
the input wires look uniform. Each gadget does the same for its gate and its auxiliary wires, since the solution reveals
only one of its shares. Both are triangular hybrids, because a form contains no later wires.
-/

noncomputable section
namespace CipherToDecoding.Garbling
open Complexity Filter Matrix

section OneScale
variable {n t : ℕ} [NeZero n] {A : Type}

/-- All the pads, given those that the key `k` selects and those that it does not. -/
def merge (k : Block n) (active : Monomial n t × F2 → A) (inactive : Monomial n t → A) (q : Monomial n t × F2) : A :=
  if q.2 = k (keyBit q.1) then active q else inactive q.1

theorem ex_merge (μ : Law A) (k : Block n) (φ : (Monomial n t × F2 → A) → ℝ) :
    (μ.iid _).ex φ = (μ.iid _).ex fun active => (μ.iid _).ex fun inactive => φ (merge k active inactive) := by
  have other := Law.pi_map_comp (fun _ : Monomial n t × F2 => μ) (e := fun S => (S, k (keyBit S) + 1))
    fun _ _ h => congrArg Prod.fst h
  have split := Law.pi_resample (fun _ : Monomial n t × F2 => μ) fun q => q.2 ≠ k (keyBit q.1)
  refine (congrArg (·.ex φ) split).symm.trans (Law.ex_congr (μ.iid _) fun active => ?_)
  refine Eq.trans (Law.ex_congr (μ.iid _) fun fresh => congrArg φ (funext fun q => ?_))
    (congrArg (·.ex fun inactive => φ (merge k active inactive)) other)
  by_cases h : q.2 = k (keyBit q.1)
  · simp [merge, h]
  · simp [merge, h, F2.add_one_eq_of_ne h]

end OneScale

variable {n t cost width : ℕ → ℕ} [∀ s, NeZero (n s)] {T R : ℕ → Type} [∀ s, Bits (T s)] [∀ s, Fintype (R s)] [Few R]
  {P : ∀ s, Program (Block (n s) × T s) (cost s) (width s)} [Few fun s => Monomial (n s) (t s)]
  [Few fun s => Gate (P s) (t s)] (planted : Planted R) (G : ∀ s, Forms (P s) (t s)) (k : ∀ s, Block (n s))
  (c : ∀ s, T s) (active : ∀ s, Monomial (n s) (t s) × F2 → Sample (R s) (planted.Col s))

/-- The pads hide the columns of the input wires, even given all their matrices. -/
theorem hidden_inputs : Hidden fun s => ((planted.joint s).iid _).map fun inactive =>
    (fun q => (merge (k s) (active s) inactive q).1.1, padColumns (merge (k s) (active s) inactive)) := by
  have whole := (planted.hidden (fun _ _ => 0) fun _ _ => by simp).snd
  have column : Hidden fun s => (planted.joint s).map Prod.fst :=
    .of_alike_prod (π := fun s => unif (Matrix (R s) (planted.Col s) F2))
      (whole.congr (fun _ => by rw [Law.map_map]) fun _ => unif_prod_unif)
  have shifted (v : ∀ s, R s → F2) : Hidden fun s => (planted.joint s).map fun p => (p.1.1, p.1.2 + v s) := by
    simpa only [Law.map_map] using
      column.map Easy.id (Easy.id.snd.add (.const v)) (.of_forall fun s _ => law_add_right (v s))
  have all := Hidden.triangular (J := fun s => Monomial (n s) (t s)) (μ := fun s _ => planted.joint s)
    (x := fun _ _ p => p.1.1) (y := fun s S p => p.1.2 + (active s (S, k s (keyBit S))).1.2) (fun _ S => S.val.card)
    (fun s ω l => ∑ S : Monomial (n s) (t s) with l.val.card < S.val.card,
      ∑ b, selectorCoeff S b l • (merge (k s) (active s) ω (S, b)).1.2)
    (fun s l ω ω' same => Finset.sum_congr rfl fun S hS => by simp only [merge, same S (Finset.mem_filter.1 hS).2])
    fun S => shifted fun s => (active s (S s, k s (keyBit (S s)))).1.2
  have matrices : Easy fun s => merge (k s) fun q => (active s q).1.1 :=
    .proj fun s => by unfold merge; fun_prop
  refine (all.map_side matrices).congr fun s => ?_
  rw [Law.map_map]
  refine Law.map_congr _ fun ω => Prod.ext (funext fun q => ?_) (funext fun l => ?_)
  · simp only [merge]
    split_ifs <;> rfl
  · refine (attach_triangular _ (fun S : Monomial (n s) (t s) => S.val.card) l l fun S b le => ?_).trans
      (congrArg (· + _) ?_)
    · have : l.val ≠ S.val.erase (keyBit S) := fun h => (h ▸ Finset.card_erase_lt_of_mem (keyBit_mem S)).not_ge le
      rw [selectorCoeff, ite_eq_right this]
      split_ifs with h <;> simp [h]
    · rcases F2.eq_zero_or_one (k s (keyBit l)) with h | h <;> simp [F2.sum_univ, merge, h, add_comm]

/-- The gadgets hide their own matrices and the columns of the gates, even given the shares in the solution. -/
theorem hidden_gates (enough : ∀ s, planted.weight s ≤ 2 ^ t s) :
    Hidden fun s => ((planted.joint s).iid _).map fun gadget =>
      ((G s).shares gadget (k s), fun j => ((gadget j).1.1, (G s).columns gadget (c s) (.inr j))) := by
  have all := Hidden.triangular (J := fun s => Gate (P s) (t s)) (μ := fun s _ => planted.joint s)
    (x := fun s j p => share ((G s).pick j (k s)) p.2) (y := fun _ _ p => p.1) (fun s => rank (P s) (t s))
    (fun s ω l => (0, ∑ j with rank (P s) (t s) l < rank (P s) (t s) j,
      ∑ b, (G s).coeff j b (c s) (.inr l) • (ω j).1.1 *ᵥ share b (ω j).2))
    (fun s l ω ω' same => congrArg _ (Finset.sum_congr rfl fun j hj => by rw [same j (Finset.mem_filter.1 hj).2]))
    fun j => planted.hidden (fun s => share ((G s).pick (j s) (k s))) fun _ => hammingNorm_share _
  refine all.of_alike (.of_eventually_eq (planted.solves.mono fun s solves => Law.map_congr_support _ fun ω hω => ?_))
  refine Prod.ext rfl (funext fun l => Prod.ext (add_zero _).symm ?_)
  obtain ⟨solves, light⟩ := solves _ (Law.mem_support_pi.1 hω l)
  refine (attach_triangular _ (rank (P s) (t s)) l (Sum.inr l) fun j b => (G s).triangular j b (c s) l).trans
    (congrArg (· + _) ?_)
  rw [← Matrix.mulVec_sum, sum_share (by simpa using light.trans (enough s)), solves]

variable {dec : ∀ s, Block (n s) × T s → Monomial (n s) (t s) × planted.Col s → F2} (O : ∀ s, Outputs (P s) (dec s))

/-- All the columns are pseudorandom given the solution. -/
theorem hidden_columns (enough : ∀ s, planted.weight s ≤ 2 ^ t s) :
    Hidden fun s => (((planted.joint s).iid _).prod ((planted.joint s).iid _)).map fun ω =>
      (solution (G s) ((G s).shares ω.2 (k s)) (k s, c s),
        columns (G s) (O s) (merge (k s) (active s) ω.1) ω.2 (c s)) := by
  have both := (hidden_inputs planted k active).pair (hidden_gates planted G k c enough)
    fun s gadget S => (G s).columns gadget (c s) (.inl S)
  have entry (s) (r : R s) (i : planted.Col s) : IsProj fun H : Matrix (R s) (planted.Col s) F2 => H r i :=
    (IsProj.apply i).comp (IsProj.apply (δ := fun _ : R s => planted.Col s → F2) r)
  -- what is attached to the outputs depends only on the matrices of the pads, which the distinguisher was given
  refine (both.map (f := fun s x => solution (G s) x.2 (k s, c s))
    (g := fun s p => Sum.elim (Sum.elim p.2.1 (fun j => (p.2.2 j).2) + (O s).columns p.1.1 (c s))
      fun (a : Gate (P s) (t s) × planted.Col s) r => (p.2.2 a.1).1 r a.2)
    (.proj fun s => .sumElim (.const _) (.pi fun a => .const_mul _ (by fun_prop)))
    (.affine fun s => .pi ?_) (.of_forall fun s x => law_bijective ?_)).congr fun s => ?_
  · rintro (w | a)
    · refine .add ((IsProj.apply w).comp (.sumElim (by fun_prop) (by fun_prop))).isAffine
        (.sum _ fun q => .sum _ fun i => .const_smul _ (.pi fun r => IsProj.isAffine ?_))
      exact (entry s r i).comp ((IsProj.apply q).comp IsProj.id.fst.fst)
    · exact .pi fun r => ((entry s r a.2).comp ((IsProj.apply a.1).comp IsProj.id.snd.snd).fst).isAffine
  · refine Function.bijective_iff_has_inverse.2
      ⟨fun y => (fun S => y (.inl (.inl S)) - (O s).columns x.1 (c s) (.inl S),
        fun j => (fun r i => y (.inr (j, i)) r, y (.inl (.inr j)) - (O s).columns x.1 (c s) (.inr j))),
        fun y => ?_, fun y => ?_⟩
    · exact Prod.ext (funext fun S => add_sub_cancel_right _ _)
        (funext fun j => Prod.ext rfl (add_sub_cancel_right _ _))
    · funext w
      rcases w with (S | j) | a
      exacts [sub_add_cancel _ _, sub_add_cancel _ _, rfl]
  · rw [Law.map_map]
    refine Law.map_congr _ fun ω => Prod.ext rfl (funext ?_)
    rintro ((S | j) | a)
    all_goals simp only [columns, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.zero_apply, zero_add]

end CipherToDecoding.Garbling
