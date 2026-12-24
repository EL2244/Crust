import EvaluationWithoutOT.OneOracle.Fixing.Tables
import EvaluationWithoutOT.OneOracle.Fixing.Dense

/-!
# The extension of the oracle

The answers of the oracle would make its cells dependent, since they involve a search for the secret keys. So, as in
Sections 7.1 and 8.1, we condition on more than the answer: on the result of the search, and on each cell that was read.
-/

noncomputable section
namespace EvaluationWithoutOT
open Classical

/-- The secret keys of a header, and perhaps one cell of their session with its value. A number that is too large to be
a key says that the public key has none. -/
structure Finding (Addr : Type) where
  header : Header
  keys : Role → ℕ
  cell : Option (Addr × ℕ)

variable {Addr Req Ans α : Type} (S : ℕ → Service Addr Req Ans)

/-- The finding is true of the tables `O`. -/
structure Finding.Holds (f : Finding Addr) (O : Tables Addr) : Prop where
  keys : ∀ j a, IsKeyFor S O (f.header.key j) a ↔ a < (S f.header.κ).keys ∧ a = f.keys j
  cell : ∀ a v, f.cell = some (a, v) → O (.data f.header.κ f.keys a) = v

/-- The finding has a security parameter of at most `s`, and all its numbers are in range. -/
structure Finding.Small (s : ℕ) (f : Finding Addr) : Prop where
  κ : f.header.κ ≤ s
  header : ∀ j, f.header.pk j < (S f.header.κ).publicKeys f.header.κ
  keys : ∀ j, f.keys j ≤ (S f.header.κ).keys
  cell : ∀ a v, f.cell = some (a, v) → a ∈ (S f.header.κ).cells ∧ (v = 0 ∨ v ∈ ((S f.header.κ).cellLaw a).support)

/-- The tables up to the security parameter `s`, with findings as the facts about them. -/
def findings (s : ℕ) : Evidence (Tables Addr) (Finding Addr) :=
  ⟨tablesLaw S s, fun O => ∀ κ ≤ s, CollisionFree S O κ, Finding.Holds S⟩

/-- The result of the search for the secret keys of a header. -/
def keysFound (O : Tables Addr) (H : Header) (j : Role) : ℕ := (theOnly (IsKeyFor S O (H.key j))).getD (S H.κ).keys

/-- The true finding about the header `H` and the address `a`. -/
def findingAt (O : Tables Addr) (H : Header) (a : Option Addr) : Finding Addr :=
  ⟨H, keysFound S O H, a.map fun a => (a, O (.data H.κ (keysFound S O H) a))⟩

/-- The finding that gives the public key of `k`. -/
def findingFor (O : Tables Addr) (k : Key) : Finding Addr := findingAt S O ⟨k.κ, fun _ => O (.gen k)⟩ none

variable {S} {O O' : Tables Addr} {H : Header} {a : Option Addr} {s : ℕ} {k : Key}

theorem holds_findingAt (free : CollisionFree S O H.κ) (a : Option Addr) : (findingAt S O H a).Holds S O where
  keys j b := by
    change IsKeyFor S O (H.key j) b ↔ b < (S H.κ).keys ∧ b = (theOnly (IsKeyFor S O (H.key j))).getD (S H.κ).keys
    constructor
    · exact fun h => ⟨h.1, by rw [theOnly_eq_some.2 ⟨h, fun c hc => free _ _ _ _ hc h⟩]; rfl⟩
    · cases e : theOnly (IsKeyFor S O (H.key j)) with
      | none => exact fun h => absurd h.2 h.1.ne
      | some c => exact fun h => h.2 ▸ (theOnly_eq_some.1 e).1
  cell b v h := by cases a <;> cases h; rfl

theorem Finding.Holds.same_keys {f : Finding Addr} (h : f.Holds S O) (h' : f.Holds S O') (j : Role) :
    IsKeyFor S O' (f.header.key j) = IsKeyFor S O (f.header.key j) :=
  funext fun a => propext ((h'.keys j a).trans (h.keys j a).symm)

/-- A finding determines itself: whoever looks in the same place finds the same. -/
theorem findingAt_eq (free : CollisionFree S O H.κ) (h : (findingAt S O H a).Holds S O') :
    findingAt S O' H a = findingAt S O H a := by
  have keys : keysFound S O' H = keysFound S O H := funext fun j =>
    congrArg (fun P => (theOnly P).getD (S H.κ).keys) ((holds_findingAt free a).same_keys h j)
  cases a with
  | none => simp [findingAt, keys]
  | some a => simpa [findingAt, keys] using h.cell a _ rfl

theorem small_findingAt (hO : O ∈ (tablesLaw S s).support) (le : H.κ ≤ s)
    (range : ∀ j, H.pk j < (S H.κ).publicKeys H.κ) (random : ∀ b, a = some b → b ∈ (S H.κ).cells) :
    (findingAt S O H a).Small S s := by
  refine ⟨le, range, fun j => ?_, fun b v h => ?_⟩
  · change (theOnly (IsKeyFor S O (H.key j))).getD (S H.κ).keys ≤ (S H.κ).keys
    cases e : theOnly (IsKeyFor S O (H.key j)) with
    | none => exact le_rfl
    | some c => exact (theOnly_eq_some.1 e).1.1.le
  · cases a <;> cases h
    refine ⟨random _ rfl, ?_⟩
    by_cases live : (Cell.data H.κ (keysFound S O H) b).Live S
    exacts [.inr (by simpa only [Cell.law, findingAt] using mem_law_of_live hO live le),
      .inl (eq_zero_of_dead hO fun h => live h.1)]

theorem small_findingFor (hO : O ∈ (tablesLaw S s).support) (le : k.κ ≤ s) : (findingFor S O k).Small S s :=
  small_findingAt hO le (fun _ => gen_lt_publicKeys hO k) (by simp)

theorem findingFor_keys (free : CollisionFree S O k.κ) (valid : k.Valid S) : (findingFor S O k).keys k.role = k.val :=
  (((holds_findingAt (H := ⟨k.κ, fun _ => O (.gen k)⟩) free none).keys k.role k.val).1 ⟨valid, rfl⟩).2.symm

theorem findingFor_eq (free : CollisionFree S O k.κ) (valid : k.Valid S) (h : (findingFor S O k).Holds S O') :
    findingFor S O' k = findingFor S O k ∧ O' (.gen k) = O (.gen k) := by
  have same : O' (.gen k) = O (.gen k) := ((h.keys k.role k.val).2 ⟨valid, (findingFor_keys free valid).symm⟩).2
  exact ⟨by rw [findingFor, same]; exact findingAt_eq (H := ⟨k.κ, fun _ => O (.gen k)⟩) free h, same⟩

/-! ## Few findings certify an answer -/

theorem eq_of_not_live (hO : O ∈ (tablesLaw S s).support) (hO' : O' ∈ (tablesLaw S s).support) {c : Cell Addr}
    (dead : ¬c.Live S) : O' c = O c :=
  (eq_zero_of_dead hO' fun h => dead h.1).trans (eq_zero_of_dead hO fun h => dead h.1).symm

/-- A function of the keys of a header, and of the cells `F` of its session, is certified by `|F| + 1` findings. -/
theorem certified_header (le : H.κ ≤ s) (range : ∀ j, H.pk j < (S H.κ).publicKeys H.κ) (F : Finset Addr)
    {g : Tables Addr → α} (det : ∀ O O', (∀ j, IsKeyFor S O' (H.key j) = IsKeyFor S O (H.key j)) →
      (∀ sk, resolve S O H = some sk → ∀ a ∈ F, O' (.data H.κ sk a) = O (.data H.κ sk a)) → g O' = g O) :
    (findings S s).Certified (Finding.Small S s) (F.card + 1) g := by
  let read : Finset (Option Addr) := insert none ((F.filter (· ∈ (S H.κ).cells)).image some)
  refine ⟨fun O => read.image (findingAt S O H), fun O hO normal => ?_, fun O hO => ⟨?_, ?_⟩⟩
  · have free := normal _ le
    refine ⟨Finset.forall_mem_image.2 fun a _ => holds_findingAt free a, fun O' hO' all => ?_⟩
    have holds (a) (ha : a ∈ read) : (findingAt S O H a).Holds S O' := all _ (Finset.mem_image_of_mem _ ha)
    refine ⟨Finset.image_congr fun a ha => findingAt_eq free (holds a ha),
      det O O' ((holds_findingAt free none).same_keys (holds none (by simp [read]))) fun sk found a ha => ?_⟩
    obtain rfl : sk = keysFound S O H := funext fun j =>
      (((holds_findingAt free none).keys j _).1 ((theOnly_eq_some.1 found).1 j)).2
    by_cases random : a ∈ (S H.κ).cells
    · exact (holds (some a) (by simp [read, ha, random])).cell a _ rfl
    · exact eq_of_not_live hO hO' (c := .data ..) fun live => random live.2
  · exact Finset.card_image_le.trans ((Finset.card_insert_le ..).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans (Finset.card_filter_le ..))))
  · refine Finset.forall_mem_image.2 fun a ha => small_findingAt hO le range ?_
    rintro b rfl
    exact (by simpa [read] using ha : b ∈ F ∧ _).2

theorem IsKeyFor.lt_publicKeys {p : PublicKey} {a : ℕ} (h : IsKeyFor S O p a) (hO : O ∈ (tablesLaw S s).support) :
    p.val < (S p.κ).publicKeys p.κ :=
  h.2 ▸ gen_lt_publicKeys hO ⟨p.κ, p.role, a⟩

theorem certified_gen (le : k.κ ≤ s) : (findings S s).Certified (Finding.Small S s) 1 (oracle S · (.gen k)) := by
  by_cases valid : k.Valid S
  · refine ⟨fun O => {findingFor S O k}, fun O _ normal => ⟨fun f hf => ?_, fun O' _ all => ?_⟩,
      fun O hO => ⟨by simp, by simpa using small_findingFor hO le⟩⟩
    · exact Finset.mem_singleton.1 hf ▸ holds_findingAt (H := ⟨k.κ, _⟩) (normal _ le) none
    · simpa [oracle] using findingFor_eq (normal _ le) valid (all _ (Finset.mem_singleton_self _))
  · exact .const fun O hO O' hO' => congrArg Answer.number (eq_of_not_live hO hO' (c := .gen k) valid)

theorem certified_test {p : PublicKey} (le : p.κ ≤ s) :
    (findings S s).Certified (Finding.Small S s) 1 (oracle S · (.test p)) := by
  by_cases range : p.val < (S p.κ).publicKeys p.κ
  · refine (certified_header (H := ⟨p.κ, fun _ => p.val⟩) le (fun _ => range) ∅ fun O O' keys _ => ?_).mono (by simp)
    simp only [oracle, show IsKeyFor S O' p = IsKeyFor S O p from keys p.role]
  · exact .const fun O hO O' hO' => congrArg Answer.bit (decide_eq_decide.2
      (iff_of_false (fun ⟨_, h⟩ => range (h.lt_publicKeys hO')) fun ⟨_, h⟩ => range (h.lt_publicKeys hO)))

theorem certified_ask (le : H.κ ≤ s) (shown : Role → Option ℕ) {r : Req} {F : Finset Addr}
    (reads : ∀ J, DependsOn ((S H.κ).serve J r) F) :
    (findings S s).Certified (Finding.Small S s) (F.card + 1) (oracle S · (.ask H shown r)) := by
  by_cases range : ∀ j, H.pk j < (S H.κ).publicKeys H.κ
  · refine certified_header le range F fun O O' keys cells => ?_
    have same : resolve S O' H = resolve S O H := by simp only [resolve, keys]
    simp only [oracle, same]
    cases found : resolve S O H with
    | none => rfl
    | some sk => exact congrArg (fun a => Answer.reply (some a)) (reads _ (cells sk found))
  · have lost {O : Tables Addr} (hO : O ∈ (tablesLaw S s).support) : resolve S O H = none :=
      Option.eq_none_iff_forall_ne_some.2 fun sk found => range fun j =>
        ((theOnly_eq_some.1 found).1 j).lt_publicKeys hO
    exact .const fun O hO O' hO' => by simp [oracle, lost hO, lost hO']

/-- Each answer is certified by one finding for the keys and one for each cell that was read. -/
theorem certified_oracle {n : ℕ} (q : Query Req) (le : q.κ ≤ s)
    (reads : ∀ r, ∃ F : Finset Addr, F.card ≤ n ∧ ∀ J, DependsOn ((S q.κ).serve J r) F) :
    (findings S s).Certified (Finding.Small S s) (n + 1) (oracle S · q) := by
  cases q with
  | gen k => exact (certified_gen le).mono (by omega)
  | test p => exact (certified_test le).mono (by omega)
  | ask H shown r =>
    obtain ⟨F, few, reads⟩ := reads r
    exact (certified_ask le shown reads).mono (by omega)

/-- Cheap queries see only small security parameters. -/
theorem Queryable.dependsOn_tables {n : ℕ} {g : (Query Req → Answer Ans) → α} (hg : Queryable (cheap S s) n g) :
    DependsOn (fun O => g (oracle S O)) {c | c.κ ≤ s} := fun O O' same => by
  obtain ⟨A, within, run⟩ := hg
  simp only [← run]
  refine Cryptography.QueryAlg.run_congr fun q hq => ?_
  have le := Query.κ_le_of_cheap (within.mem_of_asked hq)
  have keys (p : PublicKey) (le : p.κ ≤ s) : IsKeyFor S O p = IsKeyFor S O' p :=
    funext fun a => by simp only [IsKeyFor, same (.gen ⟨p.κ, p.role, a⟩) le]
  cases q with
  | gen k => exact congrArg Answer.number (same (.gen k) le)
  | test p => simp only [oracle, keys p le]
  | ask H shown r =>
    have cells (sk) : session O H.κ sk = session O' H.κ sk := funext fun a => same (.data H.κ sk a) le
    simp only [oracle, resolve, fun j => keys (H.key j) le, cells]

end EvaluationWithoutOT
