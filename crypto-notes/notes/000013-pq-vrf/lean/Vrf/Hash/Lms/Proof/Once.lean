import Vrf.Hash.Lms.Proof.Octets
import Vrf.Hash.Lms.Proof.AnyKey
/-! One-time keys and signatures are those of note 000014. -/
namespace Vrf.Hash.Lms
open Common Standards.Rfc8554
open Standards (first between)
theorem vec_str {n} (x : Vector Standards.Byte n) : vec (str x) = x := by ext1 i hi; simp [vec, str]
theorem vec_sha {p} (x : Point p Bytes Bytes) {M h} (e : M = octets x.bytes) : Standards.Fips180.SHA256.bytes M h = vec (sha256 x) := by
  subst e
  rw [sha256, dite_eq_left (show _ < 2 ^ 61 from h)]
  exact (vec_str (n := 32) _).symm
variable [O : LMOTS.ParameterSet] [P : LMS.ParameterSet] (t : Listed O P) (b : Bool)
/-- g answers as the two hashes of the standard. -/
structure Agrees (g : Point O.p Bytes Bytes → Node) : Prop where
  once (x) {M h} : M = octets x.bytes → LMOTS.H M h = vec (g x) t.sizes.1
  tree (x) {M h} : M = octets x.bytes → LMS.H M h = vec (g x) t.sizes.2.1
theorem agrees : Agrees t sha256 := by
  obtain ⟨u, v⟩ := id t
  simp only [LMOTS.Table1, LMS.Table2, List.mem_cons, List.not_mem_nil, or_false] at u v
  constructor
  · rcases u with rfl | rfl | rfl | rfl <;> exact fun x _ _ e => (Vector.cast_rfl ..).trans (vec_sha x e)
  · rcases v with rfl | rfl | rfl | rfl | rfl <;> exact fun x _ _ e => (Vector.cast_rfl ..).trans (vec_sha x e)
variable {t} {g : Point O.p Bytes Bytes → Node} (G : Agrees t g)
include G

/-- A loop over the steps a to e - 1 of a chain. -/
theorem chain {ι : Type} (v : ι → ℕ) (id : Half) (q) (i : Fin O.p) (l : List ι) (a e x) (hv : l.map v = List.range' a (e - a))
    {f : Vector Standards.Byte O.n → ι → Vector Standards.Byte O.n} (hf : ∀ y j, ∃ h₁ h₂ h₃ h, f y j = LMOTS.H ((vec id).toList ++
      (u32str (ix q) h₁).toList ++ (u16str i h₂).toList ++ (u8str (v j) h₃).toList ++ y.toList) h) :
    l.foldl f (vec x t.sizes.1) = vec (runI (t.shape b) g id q i a e x) t.sizes.1 := by
  induction l generalizing a x with
  | nil => rw [runI, run, show e - a = 0 by simpa using (congrArg List.length hv).symm]; rfl
  | cons j l ih =>
    obtain ⟨c, hc⟩ : ∃ c, e - a = c + 1 := ⟨l.length, by simpa using (congrArg List.length hv).symm⟩
    rw [hc, List.range'_succ, List.map_cons, List.cons.injEq] at hv
    obtain ⟨_, _, _, _, k⟩ := hf (vec x t.sizes.1) j
    have : i.1 % 32768 = i := Nat.mod_eq_of_lt (i.2.trans_le (t.shape b).hp.2)
    rw [List.foldl_cons, k, G.once (.step id (ix q) (.ofNat _ i) (.ofNat _ a) x) (by simp [Point.bytes, hv.1, this, -List.ofFn_succ]),
      ih (a + 1) _ (by rw [hv.2, show e - (a + 1) = c by omega]), runI, runI, run, run, hc, show e - (a + 1) = c by omega]
    congr 1
    exact (walkI_succ ..).trans (by rw [show e - 1 - c = a by omega]) |>.symm
omit P G in
theorem digit_eq {hn y Q i h h'} (e : Q = vec y hn) :
    (coef (Q.toList ++ (u16str (LMOTS.Cksm Q).toFin h).toList) i.1 O.w h').val = digits O hn y i := by
  subst e; simp only [digits, Vector.toList_append]
omit O P G in
theorem ofFn_eq {α} {n} {f : Fin n → α} (g) (h : ∀ i, f i = g i) : Vector.ofFn f = .ofFn g := congrArg _ (funext h)
omit O P G in
theorem finRange_val {a e} (h : a = e) : (List.finRange a).map Fin.val = List.range' 0 (e - 0) := by simp [h, List.range_eq_range']
omit P G in
theorem between_val {a : Fin (2 ^ O.w)} {c : ℕ} (h : a.1 = c) : (between a (2 ^ O.w - 2)).map Subtype.val = List.range' c (2 ^ O.w - 1 - c) := by
  have := LMOTS.bounds
  refine List.ext_getElem (by simp [between]; omega) fun i _ _ => by simp [between, h]
variable (g) in
/-- The one-time key of leaf q. -/
abbrev onceKey (k : Private (t.shape b)) (id : Half) (q : ℕ) : LMOTS.PrivateKey :=
  ⟨vec id, ix q, .ofFn fun i => vec (start (t.shape b) (M := Id) g k id q i) t.sizes.1⟩
theorem K_eq (k id q) : LMOTS.K (onceKey b g k id q) = vec (once (t.shape b) (M := Id) g k id q) t.sizes.1 := by
  simp only [LMOTS.K, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Fin.getElem_fin, Vector.getElem_ofFn]
  refine G.once (.pub id (ix q) (values (t.shape b) (M := Id) g k id q fun _ => .last _)) ?_
  rw [ofFn_eq (fun i => vec (values (t.shape b) (M := Id) g k id q (fun _ => .last _) i) t.sizes.1) fun i => ?_, flatten_vec]
  · simp [Point.bytes, -List.ofFn_succ]
  · rw [values_eq]; exact chain b G Fin.val id q i _ 0 _ _ (finRange_val rfl) fun _ _ => ⟨_, _, _, _, rfl⟩
theorem sign_once (k) (pk : Key) (q msg C hm) : ∃ S,
    LMOTS.sign (onceKey b g k pk.salt q) (octets msg) (some (vec C t.sizes.1)) hm = some S ∧
    S.toList = octets (onceBytes t b (sign (t.shape b) (M := Id) g k pk q msg C)) := by
  refine ⟨_, rfl, ?_⟩
  simp only [List.forIn_pure_yield_eq_foldl, Id.run_pure, pure_bind, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [Vector.toList_cast, Vector.toList_append,
    ofFn_eq (fun i => vec ((sign (t.shape b) (M := Id) g k pk q msg C).2.2.1 i) t.sizes.1) fun i => ?_, flatten_vec]
  · simp only [onceBytes, Vector.toList_append, u32_list, vec_list, octets_append]; rfl
  · show _ = vec (values (t.shape b) (M := Id) g k pk.salt q _ i) _
    rw [values_eq]
    exact chain b G Fin.val pk.salt q i _ 0 _ _ (finRange_val (digit_eq (G.once (.digest pk.salt (ix q) C msg)
      (by simp [Point.bytes, -List.ofFn_succ])))) fun _ _ => ⟨_, _, _, _, rfl⟩
omit G in
theorem once_length (π) : (onceBytes t b π).length = 4 + O.n * (O.p + 1) := by
  have := nodes_length (List.ofFn π.2.2.1)
  rw [List.map_ofFn, List.length_ofFn] at this
  simp only [onceBytes, List.length_append, be_length, List.length_ofFn, t.sizes.1]
  exact (congrArg _ this).trans (by show _ + 32 * O.p = _; omega)
theorem candidate_once (π : Proof (t.shape b) Bytes) (id q hm) :
    LMOTS.candidate (octets (onceBytes t b π)) (octets π.1) (vec id) (ix q) hm = some (vec (extractI (t.shape b) g id q π) t.sizes.1) := by
  have l := once_length b π
  have c {h} : first O.n ((octets (onceBytes t b π)).drop 4) h = vec π.2.1 t.sizes.1 := first_vec _ (by
    rw [octets_drop, octets_take, onceBytes, List.append_assoc, List.drop_left' (be_length ..), List.take_left' List.length_ofFn])
  have y (i : Fin O.p) {h} : first O.n ((octets (onceBytes t b π)).drop (4 + O.n * (i + 1))) h = vec (π.2.2.1 i) t.sizes.1 := first_vec _ (by
    rw [octets_drop, octets_take, onceBytes, t.sizes.1, show 4 + 32 * (i + 1) = 36 + 32 * i.1 by omega, ← List.drop_drop,
      List.drop_left' (by simp [be_length]), ← List.append_nil (List.flatten _), piece _ (by simp) _ i (by simp), List.getElem_ofFn])
  simp only [LMOTS.candidate, List.forIn_pure_yield_eq_foldl, Id.run_pure, pure_bind, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [dite_eq_right (by simp [l]), ite_eq_right (not_not.2 (read_be (by rw [octets_take, onceBytes, List.append_assoc, List.take_left' (be_length ..)]))),
    dite_eq_right (by simp [l])]
  let z (i : Fin O.p) := runI (t.shape b) g id q i (digits O t.sizes.1 (g (.digest id (ix q) π.2.1 π.1)) i) (2 ^ O.w - 1) (π.2.2.1 i)
  refine congrArg some ((G.once (.pub id (ix q) z) ?_).trans (congrArg (fun y => vec (g (.pub id (ix q) y)) t.sizes.1) (each_id _).symm))
  rw [ofFn_eq (fun i => vec (z i) t.sizes.1) fun i => ?_, flatten_vec]
  · simp [Point.bytes, -List.ofFn_succ]
  · rw [y i]
    refine chain b G Subtype.val id q i _ _ _ _ (between_val (digit_eq (G.once (.digest id (ix q) π.2.1 π.1) ?_))) fun _ _ => ⟨_, _, _, _, rfl⟩
    rw [c]; simp [Point.bytes, -List.ofFn_succ]
end Vrf.Hash.Lms
