import Vrf.Symmetric.Rows.Proof.AesSpec
import Vrf.Symmetric.Rows.Proof.AesLr
/-! # Whole calls of AES: degrees, and exactness on bits -/
noncomputable section
namespace Vrf.Symmetric.Rows.Aes
open Vole Polynomial

/-! ## Lists of constraints that are defined over every ring -/
def Natural (d : ℕ) (F : (A : Type) → [CommRing A] → [Algebra F2 A] → (ℕ → A) → List A) : Prop :=
  ∀ (A B : Type) [CommRing A] [Algebra F2 A] [CommRing B] [Algebra F2 B] (L : Lr A B) w w', L.v 1 w w' → L.l d (F A w) (F B w')
section
variable {K : Type} [Field K] [Algebra F2 K] {d ℓ : ℕ} {F : (A : Type) → [CommRing A] → [Algebra F2 A] → (ℕ → A) → List A} (h : Natural d F)
include h
theorem Natural.deg (n) : Deg d fun x : Fin ℓ → K => (F K (wire x)).getD n 0 := fun e p hp =>
  ⟨(F K[X] (wire p)).getD n 0, Lr.getD (h _ _ (.deg e) _ (wire p) (Lr.wire fun i => (hp i).trans (one_mul e).ge)) n, fun t =>
    (Lr.getD (h _ _ (.hom (evalRingHom t)) (wire p) _ (Lr.wire fun _ => rfl)) n).symm⟩
theorem Natural.meets {N} (w : Bits (Fin ℓ)) (len : (F F2 (wire w)).length = N) :
    (∀ n : Fin N, (F K (wire (algebraMap F2 K ∘ w))).getD n 0 = 0) ↔ Zeros (F F2 (wire w)) := by
  have e (n) : (F K (wire (algebraMap F2 K ∘ w))).getD n 0 = algebraMap F2 K ((F F2 (wire w)).getD n 0) :=
    (Lr.getD (h _ _ (.hom (algebraMap F2 K)) (wire w) _ (Lr.wire fun _ => rfl)) n).symm
  subst len
  simp only [e, map_eq_zero, Zeros, List.forall_mem_iff_get]
  exact forall_congr' fun n => by simp
end
section
variable {A : Type} [CommRing A] {k : ℕ → State A} {R : ℕ} {w : ℕ → A}
theorem length_pair (x v : Byte A) : (pair x v).length = 16 := by simp [pair]
theorem length_keyChecks (key a) : (keyChecks w key a).length = 640 := length_flat (m := 64) fun _ => length_flat (m := 16) fun _ => length_pair ..
theorem length_layers (l x r n) : (layers k R w l x r n).2.length = 128 * l.count true := by
  induction l generalizing x r n with
  | nil => rfl
  | cons b l ih => cases b <;> simp [layers, ih, length_flat (m := 8)]; omega
theorem length_encrypt (a l x r n) : (encrypt k R w a l x r n).2.length = checks l := by
  induction l generalizing x r n with
  | nil => rfl
  | cons p l ih => simp [encrypt, ih, length_layers, length_flat fun _ => length_pair _ _, checks]; omega
end
section
variable {A B : Type} [CommRing A] [Algebra F2 A] [CommRing B] [Algebra F2 B] {L : Lr A B} {w w'} (hw : L.v 1 w w') {D : ℕ} {l : List Step}
include hw
theorem Lr.block {k k'} (hk : ∀ r, L.s 1 (k r) (k' r)) (f : ∀ p ∈ deep, p.Fits D) (a y n) : L.l D (block w k a y n) (block w' k' a y n) :=
  (Lr.encrypt hk hw (.some (Lr.known y)) _ f (Lr.sadd (hk 0) (Lr.known a)) _ _).2
theorem Lr.sums {k k'} (hk : ∀ r, L.s 1 (k r) (k' r)) (f : ∀ p ∈ l, p.Fits D) (a b y n) : L.l D (Aes.sum w k l a b y n) (Aes.sum w' k' l a b y n) :=
  have z := Lr.encrypt (R := 10) hk hw .none _ f (Lr.sadd (hk 0) (Lr.known a)) 0 n
  Lr.append z.2 (Lr.encrypt hk hw (.some (Lr.sadd z.1 (Lr.known y))) _ f (Lr.sadd (hk 0) (Lr.known b)) _ _).2
theorem Lr.mode (m) (f : ∀ p ∈ l, p.Fits D) (a b y n) : L.l D (mode w m l a b y n) (mode w' m l a b y n) :=
  (Lr.encrypt (fun _ _ _ => Lr.bit _) hw (.some (Lr.sadd (Lr.grid hw _ _ _) (Lr.known y))) _ f
    (Lr.sadd (fun _ _ => Lr.bit _) (Lr.sadd (Lr.grid hw _ _ _) (Lr.known b))) _ _).2
end
theorem fits_deep : ∀ p ∈ deep, p.Fits 15 := by simp [deep, Step.Fits, Fits, grown]
theorem fits_triples : ∀ p ∈ triples, p.Fits 15 := by simp [triples, Step.Fits, Fits, grown]

/-! ## On bits -/
section
variable {R : ℕ} {k k' : ℕ → State F2} (h : ∀ r ≤ R, k r = k' r)
include h
theorem hints_congr (l x r) (e : r + l.length ≤ R) : hints R k l x r = hints R k' l x r := by
  induction l generalizing x r with
  | nil => rfl
  | cons b l ih => simp only [List.length_cons] at e; rw [hints, hints, ih _ _ (by omega), up, up, h _ (by omega)]
theorem trace_congr (g l x r) (e : r + (l.map Step.len).sum ≤ R) : trace R k g l x r = trace R k' g l x r := by
  induction l generalizing x r with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons] at e
    rw [trace, trace, ih _ _ (by omega), run_congr h _ _ _ (by omega), hints_congr h _ _ _ (by unfold Step.len at e; omega)]
end
theorem plainKeys_congr {m} (hm : m ≠ 0) {key key' : ℕ → F2} (h : ∀ i < 32 * m, key i = key' i) : plainKeys m key = plainKeys m key' := by
  have W (i) : words m key (fun _ t => binv ∘ t) i = words m key' (fun _ t => binv ∘ t) i := by
    induction i using Nat.strong_induction_on with | _ i ih =>
    rw [words, words.eq_1 _ key']
    split
    · ext a b; exact h _ (by omega)
    · rw [ih (i - m) (by omega)]; dsimp only; rw [ih (i - 1) (by omega)]
  ext1 r; ext1 i; exact congrFun (W _) _
variable {w : ℕ → F2} {l : List Step} {n : ℕ}
section
variable {m : ℕ} (hm : m = 4 ∨ m = 6) {c : Bits (Fin (32 * m))} {k : ℕ → State F2} (hk : ∀ r ≤ m + 6, k r = plainKeys m (wire c) r)
  (hl : (l.map Step.len).sum = m + 6)
include hm hk hl
theorem run_eq (a) : run (m + 6) k (l.map Step.len).sum 0 (k 0 + known a) = known (aes _ c a) := by
  rw [hl, run_congr hk _ _ _ (by omega), hk 0 (by omega), run_aes hm]
theorem call_forces {o a} (h : Zeros (encrypt k (m + 6) w o l (k 0 + known a) 0 n).2) :
    (encrypt k (m + 6) w o l (k 0 + known a) 0 n).1 = known (aes _ c a) ∧ ∀ z ∈ o, z = known (aes _ c a) := by
  have e := (encrypt_forces _ _ _ _ _ h).trans (run_eq hm hk hl a)
  refine ⟨e, fun z hz => ?_⟩
  obtain rfl : o = some z := hz
  rwa [encrypt_last _ _ _ _ _ (by rintro rfl; simp at hl) (by omega)] at e
theorem call_honest {o : Option (State F2)} {a} (ho : ∀ z ∈ o, z = known (aes _ c a))
    (h : Has w n (trace (m + 6) (plainKeys m (wire c)) o.isSome l (plainKeys m (wire c) 0 + known a) 0)) :
    Zeros (encrypt k (m + 6) w o l (k 0 + known a) 0 n).2 :=
  encrypt_honest _ _ _ _ _ (fun z hz => ⟨by omega, (ho z hz).trans (run_eq hm hk hl a).symm⟩)
    (by rwa [trace_congr hk _ _ _ _ (by omega), hk 0 (by omega)])
end
theorem add_swap {a b y : Blk} : (known a + known y : State F2) = known b ↔ y = a + b := by
  rw [← known_add]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← known_inj h]; ext i; simp only [Pi.add_apply]; generalize a i = s, y i = t; revert s t; decide
  · rw [h]; congr 1; ext i; simp only [Pi.add_apply]; generalize a i = s, b i = t; revert s t; decide
section
variable {c : Blk} {k : ℕ → State F2} (hk : ∀ r ≤ 10, k r = plainKeys 4 (wire c) r)
include hk
theorem block_forces {a y} (h : Zeros (block w k a y n)) : aes 128 c a = y :=
  (known_inj ((call_forces (m := 4) (.inl rfl) hk rfl h).2 _ rfl)).symm
theorem block_honest {a y} (e : aes 128 c a = y) (h : Has w n (blockTrace (plainKeys 4 (wire c)) a)) : Zeros (block w k a y n) :=
  call_honest (m := 4) (.inl rfl) hk rfl (fun _ hz => by cases hz; exact congrArg _ e.symm) h
theorem sum_forces (hl : (l.map Step.len).sum = 10) {a b y} (h : Zeros (sum w k l a b y n)) : y = aes 128 c a + aes 128 c b := by
  obtain ⟨h1, h2⟩ := zeros_append.1 h
  have := (call_forces (m := 4) (.inl rfl) hk hl h2).2 _ rfl
  rw [(call_forces (m := 4) (.inl rfl) hk hl h1).1] at this
  exact add_swap.1 this
theorem sum_honest (hl : (l.map Step.len).sum = 10) {a b y} (e : y = aes 128 c a + aes 128 c b)
    (h : Has w n (sumTrace (plainKeys 4 (wire c)) l a b)) : Zeros (sum w k l a b y n) := by
  obtain ⟨h1, h2⟩ := has_append.1 h
  rw [length_trace _ _ _ _ (by rintro rfl; simp at hl) (by omega)] at h2
  have z := call_honest (m := 4) (o := none) (.inl rfl) hk hl (fun _ hz => nomatch hz) h1
  refine zeros_append.2 ⟨z, call_honest (m := 4) (.inl rfl) hk hl (fun _ hz => ?_) h2⟩
  cases hz
  rw [(call_forces (m := 4) (.inl rfl) hk hl z).1]; exact add_swap.2 e
end
section
variable {m : ℕ} (hm : m = 4 ∨ m = 6) (hl : (l.map Step.len).sum = m + 6) {k : Blk} (hw : grid w 0 16 8 = known k) {a : Bits (Fin (32 * m))} {b y : Blk}
include hm hl hw
theorem mode_eq : mode w m l a b y n = (encrypt (plainKeys m (wire a)) (m + 6) w (some (known k + known y)) l
    (plainKeys m (wire a) 0 + known (k + b)) 0 n).2 := by rw [mode, hw, known_add]; rfl
theorem mode_forces (h : Zeros (mode w m l a b y n)) : y = modeFn m k (a, b) := by
  rw [mode_eq hm hl hw] at h
  exact (add_swap.1 ((call_forces hm (fun _ _ => rfl) hl h).2 _ rfl)).trans (add_comm ..)
theorem mode_honest (e : y = modeFn m k (a, b)) (h : Has w n (modeTrace m l a b k)) : Zeros (mode w m l a b y n) := by
  rw [mode_eq hm hl hw]
  exact call_honest hm (fun _ _ => rfl) hl (fun _ hz => by cases hz; exact add_swap.2 (e.trans (add_comm ..))) (by rwa [known_add])
end
theorem has_string {ℓ : ℕ} {l : List F2} (h : l.length ≤ ℓ) : Has (wire (string ℓ l)) 0 l := fun i hi => by
  rw [zero_add, wire, dif_pos (by omega)]; rfl
end Vrf.Symmetric.Rows.Aes
