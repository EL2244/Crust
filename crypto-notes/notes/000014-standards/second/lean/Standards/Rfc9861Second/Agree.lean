import Standards.Rfc9861.Lemmas
import Standards.Rfc9861Second.Appendix

/-! The two texts of RFC 9861 define the same functions. Each theorem has the name of the definitions that it
equates, with the first text on the left. -/
namespace Standards.Rfc9861Second.Agree
attribute [local irreducible] Rfc9861.KP Rfc9861Second.KP Rfc9861.A.KP Rfc9861Second.A.KP
set_option maxRecDepth 4000

theorem zeroBytes : @Rfc9861.zeroBytes = @Rfc9861Second.zeroBytes := rfl
theorem slice : @Rfc9861.slice = @Rfc9861Second.slice := rfl
theorem sliceFrom : @Rfc9861.sliceFrom = @Rfc9861Second.sliceFrom := rfl
theorem and {n} : @Rfc9861.instAndOpVectorByte n = Rfc9861Second.instAndOpVectorByte := rfl
theorem not {n} : @Rfc9861.A.instComplementVectorByte n = Rfc9861Second.instComplementVectorByte := rfl
theorem IsDomain : Rfc9861.IsSeparator = Rfc9861Second.IsDomain := rfl
theorem KP : Rfc9861.KP = Rfc9861Second.KP := by funext s; rw [Rfc9861.KP, Rfc9861Second.KP]
theorem pad (r) [NeZero r] (M D h) : Rfc9861.pad r M D = Rfc9861Second.pad r (M ++ [D]) h := rfl

theorem squeeze (r) [NeZero r] (L hr h st out) (ho : out.length ≤ L) :
    (Rfc9861.squeeze r L hr st out).toList = out ++ (Rfc9861Second.squeeze r h st (L - out.length)).toList := by
  fun_induction Rfc9861.squeeze r L hr st out with
  | case1 st out out' hL =>
    have : out'.length = out.length + r := by simp [out', h, Nat.min_eq_left]
    rw [Rfc9861Second.squeeze, dite_yes (by omega)]
    simp [out', Rfc9861.slice, List.take_append, List.take_of_length_le ho, List.take_take,
      show min (L - out.length) r = L - out.length by omega]
  | case2 st out out' hL ih =>
    have : out'.length = out.length + r := by simp [out', h, Nat.min_eq_left]
    rw [ih (by omega), Rfc9861Second.squeeze.eq_1 r h st, dite_no (by omega), this, Nat.sub_add_eq, KP]
    simp [out', Rfc9861.slice, Vector.toList_cast]

theorem TurboSHAKE (r c) [NeZero r] (M D L hr h) : Rfc9861.TurboSHAKE r M D L hr = Rfc9861Second.TurboSHAKE r c M D L h := by
  obtain rfl : c = 200 - r := by omega
  apply Vector.toList_inj.1
  simp only [Rfc9861.TurboSHAKE, Rfc9861Second.TurboSHAKE, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [squeeze r L hr (by omega) _ _ (by simp), KP]; rfl

theorem digits (x S) : Rfc9861.Pseudocode.digits x S = Rfc9861Second.digits x ++ S := by
  fun_induction Rfc9861.Pseudocode.digits x S with
  | case1 x S hx ih =>
    have : BitVec.ofFin (x mod 256) = BitVec.ofNat 8 x := by apply BitVec.eq_of_toNat_eq; simp; omega
    rw [ih, Rfc9861Second.digits.eq_1 x, ite_no (show ¬ x = 0 by omega), this]; simp
  | case2 x S hx => rw [Rfc9861Second.digits, ite_yes (by omega)]; rfl

theorem Pseudocode.length_encode (x h) :
    Rfc9861.Pseudocode.length_encode x h = Rfc9861Second.Pseudocode.length_encode x h := by
  simp [Rfc9861.Pseudocode.length_encode, Rfc9861Second.Pseudocode.length_encode_eq, Rfc9861Second.length_encode_eq,
    digits, BitVec.ofNatLT_eq_ofNat]

theorem length_encode (x h) : Rfc9861.length_encode x h = Rfc9861Second.length_encode x h := by
  rw [← Rfc9861.Pseudocode.length_encode_eq, Pseudocode.length_encode, Rfc9861Second.Pseudocode.length_encode_eq]

/-- The first text defines KangarooTwelve wherever the second does, and on more. -/
theorem short {M C} (h : Fits M C) : Rfc9861.Short M ∧ Rfc9861.Short C := by
  constructor <;> (unfold Rfc9861.Short; omega)

theorem short_not_fits : ∃ M C, Rfc9861.Short M ∧ Rfc9861.Short C ∧ ¬ Fits M C := by
  have ⟨M, h⟩ : ∃ M : Bytes, M.length = 256 ^ 255 - 1 := ⟨_, List.length_replicate (a := 0)⟩
  exact ⟨M, M, by unfold Rfc9861.Short; omega, by unfold Rfc9861.Short; omega, by unfold Fits; omega⟩

theorem KT (f : Rfc9861.Instance) (cv M C L h) : Rfc9861.KT @f cv M C L (short h) = Rfc9861Second.KT @f cv M C L h := by
  have fold {ι : Type} (g : ι → Bytes) (l : List ι) (F) : l.foldl (fun F i => F ++ g i) F = F ++ l.flatMap g := by
    induction l generalizing F <;> simp [*]
  have range {n : Nat} (g : Nat → Bytes) : (between 1 n).flatMap (fun i => g i.val) = (List.range' 1 n).flatMap g := by
    rw [← List.flatMap_map Subtype.val g]; congr 1; exact List.ext_getElem (by simp [between]) (by simp [between])
  rw [KT_eq, Rfc9861.KT]
  dsimp only
  have e : M ++ C ++ Rfc9861Second.length_encode C.length = Rfc9861.merge M C (short h).2 := by
    rw [Rfc9861.merge, length_encode]
  simp only [e]
  split
  · rfl
  · simp only [List.forIn_pure_yield_eq_foldl, pure_bind, fold, Id.run_pure, Rfc9861.chunk, Rfc9861.slice,
      toList_first, length_encode, chain, ← range, Nat.mul_zero, List.drop_zero, Nat.zero_add, Nat.sub_zero,
      Nat.mul_one, show min 8192 (Rfc9861.merge M C (short h).2).length = 8192 by omega]

theorem ptn : Rfc9861.ptn = Rfc9861Second.ptn := by
  funext n; simp only [Rfc9861.ptn, Rfc9861Second.ptn, BitVec.ofNatLT_eq_ofNat]

theorem A.ROL64 : Rfc9861.A.ROL64 = Rfc9861Second.A.ROL64 := rfl
theorem A.RC : Rfc9861.A.RC = Rfc9861Second.A.RC := rfl

theorem A.theta : Rfc9861.A.theta = Rfc9861Second.A.theta := rfl
theorem A.rhoPi : Rfc9861.A.rhoPi = Rfc9861Second.A.rhoPi := rfl
theorem A.chi : Rfc9861.A.chi = Rfc9861Second.A.chi := rfl

theorem A.Round (l r) : Rfc9861.A.Round l r =
    Rfc9861Second.A.iota (Rfc9861Second.A.chi (Rfc9861Second.A.rhoPi (Rfc9861Second.A.theta l))) r := by
  rw [Rfc9861.A.Round, A.theta, A.rhoPi, A.chi]; rfl

theorem A.KP : Rfc9861.A.KP = Rfc9861Second.A.KP := by
  funext s; simp only [Rfc9861.A.KP, Rfc9861Second.A.KP, A.Round, slice]

theorem TurboSHAKE128 : @Rfc9861.TurboSHAKE128 = @Rfc9861Second.TurboSHAKE128 := by
  funext M D L h; exact TurboSHAKE 168 32 M D L _ rfl

theorem KT128 (M C L h) : Rfc9861.KT128 M C L (short h) = Rfc9861Second.KT128 M C L h := by
  rw [Rfc9861.KT128, KT _ _ _ _ _ h, TurboSHAKE128, Rfc9861Second.KT128]

theorem HopMAC128 (Key M C L) (h : Fits M C ∧ Key.length + 32 < 256 ^ 255) (h') :
    Rfc9861.HopMAC128 Key M C L h' = Rfc9861Second.HopMAC128 Key M C L h := by
  simp only [Rfc9861.HopMAC128, Rfc9861Second.HopMAC128, ← KT128]

theorem A.absorb128 (s o st h hr) :
    Rfc9861.A.absorb 168 32 167 hr s o st h = Rfc9861Second.A.TurboSHAKE128.absorb s o st h := by
  fun_induction Rfc9861Second.A.TurboSHAKE128.absorb s o st h <;> rw [Rfc9861.A.absorb, A.KP] <;> split <;>
    first | omega | assumption | rfl

theorem A.squeeze128 {k} (out : Vector Byte k) (L st hr) :
    Rfc9861.A.squeeze 168 hr out L st = Rfc9861Second.A.TurboSHAKE128.squeeze out L st := by
  fun_induction Rfc9861Second.A.TurboSHAKE128.squeeze out L st <;> rw [Rfc9861.A.squeeze, A.KP] <;> split <;>
    first | omega | simp only [slice, *]

theorem A.TurboSHAKE128 (M D L h) : Rfc9861.A.TurboSHAKE128 M D L h = Rfc9861Second.A.TurboSHAKE128 M D L := by
  simp only [Rfc9861.A.TurboSHAKE128, Rfc9861.A.TurboSHAKE, Rfc9861Second.A.TurboSHAKE128, A.absorb128, A.squeeze128]

theorem A.hop128 (S F o k h h' e) : (Rfc9861.A.hop @Rfc9861.A.TurboSHAKE128 32 S F o k h').1 ++
    Rfc9861.length_encode (Rfc9861.A.hop @Rfc9861.A.TurboSHAKE128 32 S F o k h').2 e ++ [0xFF, 0xFF] =
    Rfc9861Second.A.KT128.hop S F o k h := by
  fun_induction Rfc9861Second.A.KT128.hop S F o k h with
  | case1 F o k h hw b CV ih =>
    have := Rfc9861.A.hop.eq_1 @Rfc9861.A.TurboSHAKE128 32 S F o k h'
    simp only [hw, ↓reduceDIte, A.TurboSHAKE128, slice] at this
    revert e; rw [this]; exact ih _
  | case2 F o k h hw =>
    have := Rfc9861.A.hop.eq_1 @Rfc9861.A.TurboSHAKE128 32 S F o k h'
    simp only [hw, ↓reduceDIte] at this
    simp only [this, length_encode]

theorem A.KT128 (M C L h) : Rfc9861.A.KT128 M C L (short h) = Rfc9861Second.A.KT128 M C L h := by
  simp only [Rfc9861.A.KT128, Rfc9861.A.KT, A.TurboSHAKE128]
  split
  next hS => simp only [length_encode] at hS ⊢; simp only [Rfc9861Second.A.KT128, hS, ↓reduceDIte]
  next hS =>
    rw [A.hop128 (h := by
      have := length_encode_le C.length (by omega)
      refine ⟨by omega, by omega, ?_⟩; simp [length_encode]; omega)]
    simp only [length_encode] at hS ⊢
    simp only [Rfc9861Second.A.KT128, hS, ↓reduceDIte, Vector.toList_append, slice]; rfl

theorem TurboSHAKE256 : @Rfc9861.TurboSHAKE256 = @Rfc9861Second.TurboSHAKE256 := by
  funext M D L h; exact TurboSHAKE 136 64 M D L _ rfl

theorem KT256 (M C L h) : Rfc9861.KT256 M C L (short h) = Rfc9861Second.KT256 M C L h := by
  rw [Rfc9861.KT256, KT _ _ _ _ _ h, TurboSHAKE256, Rfc9861Second.KT256]

theorem HopMAC256 (Key M C L) (h : Fits M C ∧ Key.length + 64 < 256 ^ 255) (h') :
    Rfc9861.HopMAC256 Key M C L h' = Rfc9861Second.HopMAC256 Key M C L h := by
  simp only [Rfc9861.HopMAC256, Rfc9861Second.HopMAC256, ← KT256]

theorem A.absorb256 (s o st h hr) :
    Rfc9861.A.absorb 136 64 135 hr s o st h = Rfc9861Second.A.TurboSHAKE256.absorb s o st h := by
  fun_induction Rfc9861Second.A.TurboSHAKE256.absorb s o st h <;> rw [Rfc9861.A.absorb, A.KP] <;> split <;>
    first | omega | assumption | rfl

theorem A.squeeze256 {k} (out : Vector Byte k) (L st hr) :
    Rfc9861.A.squeeze 136 hr out L st = Rfc9861Second.A.TurboSHAKE256.squeeze out L st := by
  fun_induction Rfc9861Second.A.TurboSHAKE256.squeeze out L st <;> rw [Rfc9861.A.squeeze, A.KP] <;> split <;>
    first | omega | simp only [slice, *]

theorem A.TurboSHAKE256 (M D L h) : Rfc9861.A.TurboSHAKE256 M D L h = Rfc9861Second.A.TurboSHAKE256 M D L := by
  simp only [Rfc9861.A.TurboSHAKE256, Rfc9861.A.TurboSHAKE, Rfc9861Second.A.TurboSHAKE256, A.absorb256, A.squeeze256]

theorem A.hop256 (S F o k h h' e) : (Rfc9861.A.hop @Rfc9861.A.TurboSHAKE256 64 S F o k h').1 ++
    Rfc9861.length_encode (Rfc9861.A.hop @Rfc9861.A.TurboSHAKE256 64 S F o k h').2 e ++ [0xFF, 0xFF] =
    Rfc9861Second.A.KT256.hop S F o k h := by
  fun_induction Rfc9861Second.A.KT256.hop S F o k h with
  | case1 F o k h hw b CV ih =>
    have := Rfc9861.A.hop.eq_1 @Rfc9861.A.TurboSHAKE256 64 S F o k h'
    simp only [hw, ↓reduceDIte, A.TurboSHAKE256, slice] at this
    revert e; rw [this]; exact ih _
  | case2 F o k h hw =>
    have := Rfc9861.A.hop.eq_1 @Rfc9861.A.TurboSHAKE256 64 S F o k h'
    simp only [hw, ↓reduceDIte] at this
    simp only [this, length_encode]

theorem A.KT256 (M C L h) : Rfc9861.A.KT256 M C L (short h) = Rfc9861Second.A.KT256 M C L h := by
  simp only [Rfc9861.A.KT256, Rfc9861.A.KT, A.TurboSHAKE256]
  split
  next hS => simp only [length_encode] at hS ⊢; simp only [Rfc9861Second.A.KT256, hS, ↓reduceDIte]
  next hS =>
    rw [A.hop256 (h := by
      have := length_encode_le C.length (by omega)
      refine ⟨by omega, by omega, ?_⟩; simp [length_encode]; omega)]
    simp only [length_encode] at hS ⊢
    simp only [Rfc9861Second.A.KT256, hS, ↓reduceDIte, Vector.toList_append, slice]; rfl

/-- The defaults of the optional arguments. -/
theorem defaults (M L) (h : Fits M []) (_ : Rfc9861.Short M) :
    Rfc9861.TurboSHAKE128 M (L := L) = Rfc9861Second.TurboSHAKE128 M (L := L) ∧
    Rfc9861.TurboSHAKE256 M (L := L) = Rfc9861Second.TurboSHAKE256 M (L := L) ∧
    Rfc9861.KT128 M (L := L) = Rfc9861Second.KT128 M (L := L) ∧
    Rfc9861.KT256 M (L := L) = Rfc9861Second.KT256 M (L := L) :=
  ⟨by rw [TurboSHAKE128], by rw [TurboSHAKE256], KT128 _ _ _ h, KT256 _ _ _ h⟩

theorem k12_256 (M h h') : Rfc9861.k12_256 M h' = Rfc9861Second.k12_256 M h := KT128 ..
theorem k12_512 (M h h') : Rfc9861.k12_512 M h' = Rfc9861Second.k12_512 M h := KT256 ..

end Standards.Rfc9861Second.Agree
