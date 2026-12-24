import ShannonKEM.Quantum.Simulation.HashQuery.Answer
/-!
# Comparing a query with its entry

The circuits for the conditions in `Answer.lean`.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.HashQuery
open Classical Sum Function Params
variable {Ω : Type} {P : Params} {S : ℕ} {R : Ω → RandomFunction} {K : Set (Item Ω)} (seed : Seed)

theorem makes_piece (start : ℕ) (room : start + 208 ≤ 1088) : Makes R K 210 2 fun _ => piece start := by
  have distinct : Injective fun i : Fin 208 => (⟨i, by omega⟩ : Fin 256) :=
    fun _ _ h => by simpa [Fin.ext_iff] using h
  refine ((Makes.field (fun i : Fin 208 => (⟨start + i, by omega⟩ : Fin 1088))
    fun _ _ h => by simpa [Fin.ext_iff] using h).padded _ distinct).congr (by count_positions)
    fun _ x i => ?_
  rw [piece]
  split_ifs with low
  · exact (distinct.extend_apply _ _ ⟨i, low⟩).trans (bitAt_of_lt x _).symm
  · exact extend_apply' _ (0 : Bits (Fin 256)) i fun ⟨k, h⟩ => low (h ▸ k.2)

theorem decides_hasPoint (sizes : Sizes P) :
    Decides R K 1380 102 fun z : Bits (P.HashInput ⊕ Entry) => HasPoint seed (z ∘ inl) (z ∘ inr) := by
  have short := sizes.2.1
  have distinct : Injective (pointPlace (P := P)) := fun p p' h => by
    have h : (528 + (finSumFinEquiv p).1) % 1088 = (528 + (finSumFinEquiv p').1) % 1088 :=
      congrArg Fin.val (inl.inj h)
    exact finSumFinEquiv.injective (Fin.ext (by omega))
  have difference := Makes.zipFields (R := R) (K := K) (ι := P.HashInput ⊕ Entry) (· + ·)
    (fun p => inr (pointPlace p)) (fun p => inl (inr p))
    fun p p' => by cases p <;> cases p' <;> simp [distinct.eq_iff]
  exact (((Decides.bit (inr (inr 2))).and (Decides.bit (inr (inr 3))).not).and
    (((decides_seed seed).reading inl inl_injective).and (.of_sum difference (by count_positions)))).of_iff
    (by count_positions) fun _ => Iff.rfl

theorem decides_asksStep (sizes : Sizes P) :
    Decides R K 1440 154 fun z : Bits (P.HashInput ⊕ Entry) => AsksStep seed (z ∘ inl) (z ∘ inr) :=
  ((((decides_use 6 (by omega)).and (decides_step sizes)).reading inl inl_injective).and
    (decides_hasPoint seed sizes)).of_iff (by omega) fun _ => Iff.rfl

theorem decides_asksPreKey (sizes : Sizes P) :
    Decides R K 2180 206 fun z : Bits (P.HashInput ⊕ Entry) => AsksPreKey seed (z ∘ inl) (z ∘ inr) := by
  have difference := ((makes_piece (R := R) (K := K) 320 (by omega)).within (ι' := P.HashInput ⊕ Entry)
    (fun o => inr (inl o)) fun _ _ h => by simpa using h).zipField (· + ·) (fun i => inl (inl (inr i)))
    fun _ _ h => by simpa using h
  have link := Decides.of_sum difference (by count_positions)
  exact ((((decides_use 5 (by omega)).and (decides_block 0 (by omega))).reading inl inl_injective).and
    (link.and (decides_hasPoint seed sizes))).of_iff (by count_positions) fun _ => Iff.rfl

theorem decides_isSecond : Decides R K 450 126 (IsSecond (P := P) seed) := by
  have short : Decides R K 51 30 fun q : Bits P.HashInput => IsShort (linkOf q) := by
    refine (Decides.equals (ι := P.HashInput) 6 (fun i : Fin 48 => inl (inr ⟨208 + i, by omega⟩))
      (fun _ _ h => by simpa [Fin.ext_iff] using h) 0 (by count_positions)).of_iff (by count_positions)
      fun q => ⟨fun h i high => ?_, fun h => funext fun i => h _ (Nat.le_add_right ..)⟩
    obtain ⟨i, small⟩ := i
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 208 ≤ i from high)
    exact congrFun h ⟨j, by omega⟩
  exact (((decides_use 5 (by omega)).and (decides_block 1 (by omega))).and
    ((decides_seed seed).and short)).of_iff (by omega) fun q => (isSecond_iff_fields seed q).symm

theorem decides_raises (xs : Fin S → P.Point) (focus : Focus S) (i : Fin 3) :
    Decides R K 660 72 fun z : Bits (P.HashInput ⊕ Entry) => Raises xs focus (z ∘ inl) (z ∘ inr) i := by
  unfold Raises
  split_ifs
  · cases focus with
    | one n =>
      exact (Decides.equals (ι := P.HashInput ⊕ Entry) 8 (fun k : Fin 256 => inl (inr (inl k)))
        (fun _ _ h => by simpa using h) (xs n ∘ inl) (by count_positions)).of_iff (by count_positions)
        fun _ => ⟨fun h => ⟨n, rfl, h⟩, fun ⟨_, same, h⟩ => Focus.one.inj same ▸ h⟩
    | _ => exact Decides.never.of_iff (by omega) (by simp)
  have difference := Makes.zipFields (R := R) (K := K) (ι := P.HashInput ⊕ Entry) (· + ·)
    (fun k => inr (keyPlace k)) (fun k => inl (inl (inl (inr k))))
    (by rintro (_ | _) (_ | _) <;> simp [keyPlace, Fin.ext_iff])
  have key := Decides.of_sum difference (by count_positions)
  exact ((((decides_use 20 (by omega)).reading inl inl_injective).and key).and
    (Decides.bit (inr (inr i.castSucc)))).of_iff (by count_positions) fun _ => Iff.rfl

end ShannonKEM.KEM.Simulation.HashQuery
