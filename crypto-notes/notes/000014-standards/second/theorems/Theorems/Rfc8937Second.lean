import Mathlib.Algebra.BigOperators.Fin
import Standards.Rfc5869.Lemmas
import Standards.Rfc8937Second
import Theorems.Basic

/-! # RFC 8937, second text: the definitions in the words of the text, and what it asserts -/
namespace Standards.Rfc8937Second
variable {M L : Nat} {SK Message : Type}

/-! ## 3 Randomness wrapper -/

theorem G'_some (H : Hash) (Sig : SK → Message → Bytes) (F : KDF H.L L) (sk tag1) (r : Request F) (g h) :
    G' H Sig F sk tag1 r (some g) h = some (F.Expand (F.Extract (H (Sig sk tag1) h) g) r.tag2 r.n r.taken) := rfl

theorem G'_none (H : Hash) (Sig : SK → Message → Bytes) (F : KDF H.L L) (sk tag1) (r : Request F) (h) :
    G' H Sig F sk tag1 r none h = none := rfl

theorem bounded_iff (L L' n : Nat) : (L : Int) ≥ n - L' ↔ n ≤ L + L' := by omega

/-! ## 4 Tag generation -/

/-- No combination of all four values occurs twice. -/
theorem nonce_iff (run : List (Use SK Message L)) : Nonce run ↔ run.Nodup :=
  List.Pairwise.iff fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by simp

theorem counter_injective (L' : Nat) : Function.Injective (counter L') := fun i j e => by
  simpa [counter, natOfBytesBE_bytesBE, Fin.val_inj] using congrArg (natOfBytesBE ·.toList) e

/-- A counter that does not repeat is a nonce, whatever the generator gives. -/
theorem nonce_counter {L' k : Nat} (u : Fin k → Use SK Message L) (j : Fin k → Fin (2 ^ (8 * L')))
    (hj : j.Injective) (hu : ∀ i, (u i).tag2 = counter L' (j i)) : Nonce (List.ofFn u) :=
  (nonce_iff _).2 (List.nodup_ofFn.2 fun a b e =>
    hj (counter_injective L' (Vector.toList_inj.1 (by rw [← hu, ← hu, e]))))

theorem ApartInEach.inPair {run run' : List (Use SK Message L)} (h : ApartInEach run run') : ApartInPair run run' :=
  fun u hu v hv e => .inl (h u hu v hv e).1

theorem inPair_not_inEach : ∃ run run' : List (Use Unit Bool 0), ApartInPair run run' ∧ ¬ApartInEach run run' :=
  ⟨[⟨#v[], true, (), []⟩], [⟨#v[], false, (), []⟩], by simp [ApartInPair, ApartInEach]⟩

/-- The weaker reading makes tag2 a nonce across owners. -/
theorem Nonce.append {run run' : List (Use SK Message L)} (h : Nonce run) (h' : Nonce run')
    (apart : ApartInPair run run') : Nonce (run ++ run') :=
  List.pairwise_append.2 ⟨h, h', fun u hu v hv e => (apart u hu v hv e.2.2).resolve_left fun ne => ne e.2.1⟩

/-! ## 5 Application to TLS -/

theorem G'_HKDF (H Hash : Hash) (hM) (Sig : SK → Message → Bytes) (sk tag1) (r : Request (HKDF Hash H.L hM)) (g h)
    (h₁ h₂ h₃) : G' H Sig (HKDF Hash H.L hM) sk tag1 r (some g) h =
      some (Rfc5869.HKDF_Expand Hash (Rfc5869.HKDF_Extract Hash (H (Sig sk tag1) h) g h₁) r.tag2 r.n h₂ h₃) := rfl

/-! ## 6 Implementation guidance -/

theorem concatenated_cons (F : KDF M L) (salt r g calls) : concatenated F salt ((r, some g) :: calls) =
    (concatenated F salt calls).map ((wrap F salt r g).toList ++ ·) := by
  simp only [concatenated, List.mapM_cons]
  cases List.mapM (m := Option) _ calls <;> rfl

theorem concatenated_eq_none (F : KDF M L) (salt calls) :
    concatenated F salt calls = none ↔ ∃ c ∈ calls, c.2 = none := by
  induction calls with
  | nil => simp [concatenated]
  | cons c calls ih =>
    obtain ⟨r, _ | g⟩ := c
    · simp [concatenated]
    · simp [concatenated_cons, ih]

theorem length_concatenated (F : KDF M L) (salt calls x) (e : concatenated F salt calls = some x) :
    x.length = (calls.map (·.1.n)).sum := by
  induction calls generalizing x with
  | nil => cases e; rfl
  | cons c calls ih =>
    obtain ⟨r, _ | g⟩ := c
    · simp [concatenated] at e
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (concatenated_cons .. ▸ e)
      simp [ih y hy]

theorem parts_bounds (n c : Nat) [NeZero c] (j : Fin (ceilDiv n c)) : 0 < (parts n c)[j] ∧ (parts n c)[j] ≤ c := by
  have hc := Nat.pos_of_neZero c
  have : ¬n ≤ j.val * c := fun h => absurd (ceilDiv_le h) (by omega)
  simp only [parts, Fin.getElem_fin, Vector.getElem_ofFn, Nat.mul_comm c]; omega

theorem sum_parts (n c : Nat) [NeZero c] : (parts n c).sum = n := by
  have (k : Nat) : ∑ j : Fin k, min c (n - c * j.val) = min (k * c) n := by
    induction k with
    | zero => simp
    | succ k ih => simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, ih, Fin.val_last, Nat.succ_mul, Nat.mul_comm k]; omega
  rw [← Vector.sum_toList, parts, Vector.toList_ofFn, List.sum_ofFn, this, min_eq_right (le_ceilDiv_mul n c)]

/-- With HKDF it makes no difference whether the last invocation asks for the rest or for more. -/
theorem wrap_HKDF_first (Hash : Hash) (hM) (salt : Vector Byte M) (r r' : Request (HKDF Hash M hM))
    (e : r.tag2 = r'.tag2) (h : r.n ≤ r'.n) (g) :
    wrap _ salt r g = first r.n (wrap _ salt r' g) := by
  obtain ⟨_, _, _, _⟩ := r; cases e
  exact Rfc5869.HKDF_Expand_first (hL := h) (hL' := ⟨by simp, r'.taken.1⟩) ..

end Standards.Rfc8937Second
