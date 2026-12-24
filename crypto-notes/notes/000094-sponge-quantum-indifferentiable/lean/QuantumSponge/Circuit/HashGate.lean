import QuantumSponge.Circuit.Gates

/-! # One hash query gives any linear function of a hash

The response register of the hash gate is put into uniform superposition, which the query leaves as it is. The function of this
register is added to the target before the query and after it, and the difference is the function of the hash. -/

noncomputable section
namespace QuantumSponge.Circuit
open Matrix Shared.Quantum Complexity
open scoped Kronecker

theorem basisMap_prod {A B : Type} [DecidableEq A] [DecidableEq B] (u : A → A) (v : B → B) :
    basisMap u ⊗ₖ basisMap v = basisMap (Prod.map u v) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases hi : i = u k <;> simp [basisMap_apply, hi]

/-- What the hash gate adds to its response. -/
def hashWord {w : ℕ} (d : ℕ∞) (H : Hash (List Bit)) (m : Word (w + 1)) : Word w :=
  fun i => if i.val < d then H (unpad (List.ofFn m), i) else 0

theorem Runs.hashGate [Family] (d : Member → ℕ∞) (a : Member × ℕ) :
    Runs (Family.gate d) id id (fun H T => T ᵥ* hashGate (d a.1) (Family.oracle H a.1) a.2) (Fintype.card (HashQubits a.2)) 1 := by
  obtain ⟨kind, rfl⟩ := Family.kind.surjective a
  exact Runs.query (O := Family.gate d) kind

variable {P : Type} [Scale P] [Family] [Lengths P] {X α : P → Type} [∀ p, Bits (α p)] [Short α] {e : ∀ p, X p → α p} {w b : P → ℕ}

theorem Local.hashGate (g : Member) (hw : Affordable w) {m : ∀ p, X p → Word (w p + 1)} (hm : Cheap e m) :
    Local 1 e fun p H x => basisMap (· + hashWord (hashLength p g) (Family.oracle H g) (m p x)) := by
  have hw' := hw.add (narrow_const 1).affordable
  have := Short.word hw
  have := Short.word hw'
  have : Short fun p => HashQubits (w p) → Bool := ⟨(hw'.add hw).mono fun _ => by simp⟩
  refine Local.comap (e := fun p (m : Word (w p + 1)) => m)
    (U := fun p H m => basisMap (· + hashWord (hashLength p g) (Family.oracle H g) m)) ⟨?_⟩ m hm
  have gate : Fast 1 (fun p (y : HashQubits (w p) → Bool) => y) (fun p (y : HashQubits (w p) → Bool) => y)
      fun p H T => T ᵥ* QuantumSponge.hashGate (hashLength p g) (Family.oracle H g) (w p) :=
    Fast.iff_runs.2 ⟨_, hw'.add hw, fun p => (Runs.hashGate (hashLength p) (g, w p)).mono (by simp)⟩
  let code (p) (x : Word (w p + 1) × Word (w p)) : HashQubits (w p) → Bool := Sum.elim x.1.toQubits x.2.toQubits
  have split := (Cheap.const fun _ => false).pair ((Cheap.refl (e := fun p (x : Word (w p + 1) × Word (w p)) => x)).wire code
    fun p => .sumElim (.pi fun i => IsProj.toBool ((IsProj.apply i).comp IsProj.id.fst))
      (.pi fun i => IsProj.toBool ((IsProj.apply i).comp IsProj.id.snd)))
  have join := ((Cheap.refl (e := fun p x => (false, code p x))).snd.wire
    (fun p y => (Word.ofQubits (y ∘ Sum.inl), Word.ofQubits (y ∘ Sum.inr)))
    fun p => .prodMk (.pi fun i => IsProj.ofBool (.apply (Sum.inl i))) (.pi fun i => IsProj.ofBool (.apply (Sum.inr i)))).congr
    (f' := fun _ x => x) fun p x => Prod.ext x.1.ofQubits_toQubits x.2.ofQubits_toQubits
  refine gate.within (fun _ _ => false) code (fun _ _ => false) code split join split join fun p H T x => ?_
  rw [QuantumSponge.hashGate, xorOracle, vecMul_basisMap, vecMul_basisMap]
  refine congrArg (T false) (congrArg (Sum.elim _) (funext fun i => ?_))
  simp only [code, Sum.elim_comp_inl, Sum.elim_inr, Word.ofQubits_toQubits]
  by_cases inside : i.val < hashLength p g
  · simp only [Word.toQubits, Pi.add_apply, hashWord, inside, true_and, ite_true]
    exact (by decide : ∀ u v : Bit, xor (decide (u = 1)) (decide (v = 1)) = decide (u + v = 1)) _ _
  · simp [Word.toQubits, hashWord, inside]

/-- A cheap linear function of a hash is added to a register by one query. -/
theorem Local.addHash (g : Member) (hw : Affordable w) (hb : Affordable b) {m : ∀ p, X p → Word (w p + 1)} (hm : Cheap e m)
    {f : ∀ p, X p → Word (w p) → Word (b p)} (linear : ∀ p x y z, f p x (y + z) = f p x y + f p x z)
    (hf : Cheap (withRegister e fun p => Word (w p)) fun p x => f p x.1 x.2) :
    Local 1 e fun p H x => basisMap (· + f p x (hashWord (hashLength p g) (Family.oracle H g) (m p x))) := by
  have := Short.word hw
  have := Short.word hb
  have both := cheap_register (e := e) (L := fun p => Word (b p) × Word (w p))
  have spread := (Local.hadamardOn (e := e) hw (.const fun _ => 1)).onRight (R := fun p => Word (b p))
  have copy : Local 0 e fun p _ x => basisMap fun l : Word (b p) × Word (w p) => (l.1 + f p x l.2, l.2) :=
    .involution ((both.fst.add hb ((cheap_context.pair both.snd).trans
      (hf.comap fun p (x : X p × Word (b p) × Word (w p)) => (x.1, x.2.2)))).pair both.snd)
      fun _ _ _ => by simp only [add_assoc, ZModModule.add_self, add_zero]
  refine Local.hide
    (W := fun p H x => hadamardWord (w p) * basisMap (· + hashWord (hashLength p g) (Family.oracle H g) (m p x)) * hadamardWord (w p))
    (((spread.mul ((copy.mul (Local.hashGate g hw hm).onRight).mul copy)).mul spread).congr fun p H x => ?_) (fun _ => 0) fun p H x => ?_
  · generalize hashWord (hashLength p g) (Family.oracle H g) (m p x) = h
    have middle : basisMap (fun l : Word (b p) × Word (w p) => (l.1 + f p x l.2, l.2)) * (1 : Op (Word (b p))) ⊗ₖ basisMap (· + h) *
        basisMap (fun l : Word (b p) × Word (w p) => (l.1 + f p x l.2, l.2)) = basisMap (· + f p x h) ⊗ₖ basisMap (· + h) := by
      rw [← basisMap_id, basisMap_prod, basisMap_prod, basisMap_mul_basisMap, basisMap_mul_basisMap]
      refine congrArg basisMap (funext fun l => Prod.ext ?_ rfl)
      show l.1 + f p x l.2 + f p x (l.2 + h) = l.1 + f p x h
      rw [linear, add_assoc, ← add_assoc (f p x l.2), ZModModule.add_self, zero_add]
    rw [middle, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hadamardOn_one]
  · generalize hashWord (hashLength p g) (Family.oracle H g) (m p x) = h
    have fixed : basisMap (· + h) *ᵥ hadamardWord (w p) *ᵥ ket 0 = hadamardWord (w p) *ᵥ ket 0 := by
      rw [basisMap_mulVec_of_involutive fun y => by simp only [add_assoc, ZModModule.add_self, add_zero], mulVec_ket]
      funext y
      simp [hadamardWord, tensorPi_apply, hadamardBit]
    rw [← mulVec_mulVec, ← mulVec_mulVec, fixed, mulVec_mulVec, (isReflection_hadamardWord _).mul_self, one_mulVec]

/-- A fixed number of words, each added by one query. -/
theorem Local.addSum {I : Type} {v : I → ∀ p, Hash Message → X p → Word (b p)} (hb : Affordable b)
    (h : ∀ i, Local 1 e fun p H x => basisMap (· + v i p H x)) (S : Finset I) :
    Local S.card e fun p H x => basisMap (· + ∑ i ∈ S, v i p H x) := by
  classical
  have := Short.word hb
  induction S using Finset.induction_on with
  | empty => exact (Local.involution (f := fun p _ (l : Word (b p)) => l) cheap_register fun _ _ _ => rfl).congr (by simp)
  | insert i S new ih =>
    rw [Finset.card_insert_of_notMem new]
    refine ((h i).mul ih).congr fun p H x => ?_
    rw [basisMap_mul_basisMap, Finset.sum_insert new]
    exact congrArg basisMap (funext fun l => (add_assoc _ _ _).trans (congrArg (l + ·) (add_comm _ _)))

end QuantumSponge.Circuit
