import Shared.Complexity.PolyTime.Bridge
import Shared.Complexity.Classes.Recognized

/-!
# Membership in a class, for predicates on any data

`PIn e p C` says that the predicate `p`, on parameters with the code `e`, reduces to a language of `C`. It is to `C`
what `PDec e p` is to `P`, and it spares all handling of strings. The usual classes are `Robust`, which gives the rules
for "and", "or" and quantifiers over polynomially many values.
-/

noncomputable section

namespace Complexity

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {β : α → Type} [∀ a, Coded (β a)] {C D : Set Lang}
  {p q : α → Prop}

/-! ## Polynomial bounds and total maps -/

theorem PBound.le_poly_of_size_le {m n : α → ℕ} (h : PBound e n) (k : ℕ) (size : ∀ a, (e a).size ≤ k * m a + k) :
    ∃ c, ∀ a, n a ≤ poly c (m a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(2 * k + 1) ^ c + (2 * k + 2) * c, fun a => (hc a).trans ?_⟩
  have := size a
  rcases le_or_gt (m a) 1 with small | large
  · exact (Nat.pow_le_pow_left (show _ ≤ 2 * k + 1 by nlinarith) c).trans
      ((Nat.le_add_right ..).trans (Nat.le_add_left ..))
  · have power : 2 * k + 1 ≤ m a ^ (2 * k + 1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left large _)
    have base : (e a).size + 1 ≤ m a ^ (2 * k + 2) := by rw [Nat.pow_succ]; nlinarith
    refine (Nat.pow_le_pow_left base c).trans (le_trans ?_ (Nat.le_add_right ..))
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)

theorem PBound.le_poly_size {n : α → ℕ} (h : PBound e n) : ∃ c, ∀ a, n a ≤ poly c (e a).word.length :=
  h.le_poly_of_size_le 1 fun a => by rw [Tree.length_word]; omega

theorem PBound.le_poly_length {x : α → List Bool} {n : α → ℕ} (h : PBound (fun a => enc (x a)) n) :
    ∃ c, ∀ a, n a ≤ poly c (x a).length :=
  h.le_poly_of_size_le 4 fun a => (Tree.size_ofBits_le (x a)).trans (by omega)

/-- The code of the parameters is recovered from its word. -/
theorem PTree.of_word {g : α → Tree} (h : PTime e fun a => (g a).word) : PTree e g :=
  PTime.of_encode (β := fun _ => Tree) h

/-- A computed string is the value of a total map on strings at the code of the parameters. -/
theorem PTime.exists_on_strings {y : α → List Bool} (h : PTime e y) :
    ∃ g : List Bool → List Bool, PTime Coded.enc g ∧ ∀ a, g (e a).word = y a := by
  obtain ⟨M, c, run⟩ := PTime.exists_machine (x := fun a => (e a).word) (h.pull (fun a => a) (.of_word PTree.self))
  exact ⟨fun x => (M.result x ((x.length + 2) ^ c)).getD [], by ptime, fun a =>
    congrArg (Option.getD · []) (TuringMachine.result_eq_some.2 (run a))⟩

/-! ## Predicates that reduce to a class -/

/-- The predicate `p` reduces in polynomial time to a language of `C`. -/
def PIn (e : α → Tree) (p : α → Prop) (C : Set Lang) : Prop :=
  ∃ L ∈ C, ∃ f : α → List Bool, PTime e f ∧ ∀ a, p a ↔ f a ∈ L

theorem PIn.of_mem {L : Lang} {f : α → List Bool} (hL : L ∈ C) (hf : PTime e f) : PIn e (fun a => f a ∈ L) C :=
  ⟨L, hL, f, hf, fun _ => .rfl⟩

theorem PIn.congr (h : PIn e p C) (eq : ∀ a, q a ↔ p a) : PIn e q C := (funext fun a => propext (eq a) : q = p) ▸ h

theorem PIn.mono (h : PIn e p C) (le : C ⊆ D) : PIn e p D := h.imp fun _ k => ⟨le k.1, k.2⟩

theorem PIn.pull (h : PIn e p C) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PIn e' (fun a => p (φ a)) C :=
  let ⟨L, hL, _, hf, eq⟩ := h
  ⟨L, hL, _, hf.pull φ hφ, fun a => eq (φ a)⟩

theorem PIn.weaken (h : PIn e p C) : PIn (ext e β) (fun x => p x.1) C := h.pull _ ptree_ext

/-- A computed value is substituted for the last variable. -/
theorem PIn.subst {r : ∀ a, β a → Prop} {x : ∀ a, β a} (h : PIn (ext e β) (fun x => r x.1 x.2) C) (hx : PTime e x) :
    PIn e (fun a => r a (x a)) C := h.pull (fun a => ⟨a, x a⟩) hx.ptree_ext

theorem pIn_P : PIn e p P ↔ PDec e p := by
  classical
  refine ⟨fun ⟨L, hL, f, hf, eq⟩ => ((mem_P_iff.1 hL).pdec.pull f hf).congr eq, fun h => ?_⟩
  exact ⟨{x | x = [true]}, mem_P_iff.2 (PDec.polyDecidable (PDec.eq PTime.self (.const [true]))),
    fun a => [decide (p a)], by ptime, fun a => by simp⟩

theorem mem_co {L : Lang} : L ∈ co C ↔ Lᶜ ∈ C := .rfl

@[simp] theorem co_co (C : Set Lang) : co (co C) = C := Set.ext fun L => by rw [mem_co, mem_co, compl_compl]

theorem co_mono (h : C ⊆ D) : co C ⊆ co D := fun _ k => h k

theorem co_subset_comm : co C ⊆ D ↔ C ⊆ co D :=
  ⟨fun h => co_co C ▸ co_mono h, fun h => co_co D ▸ co_mono h⟩

theorem PIn.not (h : PIn e p C) : PIn e (fun a => ¬p a) (co C) :=
  let ⟨L, hL, f, hf, eq⟩ := h
  ⟨Lᶜ, by rwa [mem_co, compl_compl], f, hf, fun a => not_congr (eq a)⟩

theorem pIn_co : PIn e p (co C) ↔ PIn e (fun a => ¬p a) C :=
  ⟨fun h => co_co C ▸ h.not, fun h => h.not.congr fun _ => not_not.symm⟩

/-! ## Robust classes -/

/-- A class that contains `P` and is closed under reductions, under case distinctions, and under conjunctions and
disjunctions of polynomially many instances. -/
class Robust (C : Set Lang) : Prop where
  mem {L : Lang} : PIn enc (· ∈ L) C → L ∈ C
  of_pdec {α : Type} {e : α → Tree} {p : α → Prop} : PDec e p → PIn e p C
  cases {α : Type} {e : α → Tree} {c p q : α → Prop} :
    PDec e c → PIn e p C → PIn e q C → PIn e (fun a => c a ∧ p a ∨ ¬c a ∧ q a) C
  all {α : Type} {e : α → Tree} {n : α → ℕ} {r : α → ℕ → Prop} :
    PTime e n → PIn (ext e fun _ => ℕ) (fun x => r x.1 x.2) C → PIn e (fun a => ∀ i < n a, r a i) C
  any {α : Type} {e : α → Tree} {n : α → ℕ} {r : α → ℕ → Prop} :
    PTime e n → PIn (ext e fun _ => ℕ) (fun x => r x.1 x.2) C → PIn e (fun a => ∃ i < n a, r a i) C

instance : Robust P where
  mem h := mem_P_iff.2 (pIn_P.1 h).polyDecidable
  of_pdec := pIn_P.2
  cases hc hp hq := pIn_P.2 ((hc.and (pIn_P.1 hp)).or (hc.not.and (pIn_P.1 hq)))
  all hn h := pIn_P.2 (.ballLT hn (pIn_P.1 h))
  any hn h := pIn_P.2 (.bexLT hn (pIn_P.1 h))

section
variable [Robust C]

instance : Robust (co C) where
  mem h := Robust.mem (C := C) (pIn_co.1 h)
  of_pdec h := pIn_co.2 (Robust.of_pdec h.not)
  cases hc hp hq := pIn_co.2 ((Robust.cases hc (pIn_co.1 hp) (pIn_co.1 hq)).congr fun a => by tauto)
  all {_ _ _ r} hn h := pIn_co.2 ((Robust.any (r := fun a i => ¬r a i) hn (pIn_co.1 h)).congr fun a => by simp)
  any {_ _ _ r} hn h := pIn_co.2 ((Robust.all (r := fun a i => ¬r a i) hn (pIn_co.1 h)).congr fun a => by simp)

theorem mem_iff_pIn {L : Lang} : L ∈ C ↔ PIn enc (· ∈ L) C := ⟨fun h => .of_mem h PTime.self, Robust.mem⟩

theorem PDec.pIn (h : PDec e p) : PIn e p C := Robust.of_pdec h

theorem P_subset : P ⊆ C := fun _ h => Robust.mem (mem_P_iff.1 h).pdec.pIn

/-- The reduction can be taken to be the identity on codes. -/
theorem PIn.exists_lang (h : PIn e p C) : ∃ L ∈ C, ∀ a, p a ↔ (e a).word ∈ L := by
  obtain ⟨L, hL, f, hf, eq⟩ := h
  obtain ⟨g, hg, same⟩ := hf.exists_on_strings
  exact ⟨{x | g x ∈ L}, Robust.mem (PIn.of_mem hL hg :), fun a => by rw [eq, ← same]; rfl⟩

theorem PIn.guard (hp : PDec e p) (hq : PIn e q C) : PIn e (fun a => p a ∧ q a) C :=
  (Robust.cases hp hq (PDec.const False).pIn).congr fun _ => by simp

private theorem PIn.two (hp : PIn e p C) (hq : PIn e q C) :
    PIn (ext e fun _ => ℕ) (fun x => x.2 = 0 ∧ p x.1 ∨ ¬x.2 = 0 ∧ q x.1) C :=
  Robust.cases (by ptime) hp.weaken hq.weaken

theorem PIn.and (hp : PIn e p C) (hq : PIn e q C) : PIn e (fun a => p a ∧ q a) C :=
  (Robust.all (r := fun a i => i = 0 ∧ p a ∨ ¬i = 0 ∧ q a) (.const 2) (hp.two hq)).congr fun a =>
    ⟨fun h i _ => by tauto, fun h => ⟨by simpa using h 0, by simpa using h 1⟩⟩

theorem PIn.or (hp : PIn e p C) (hq : PIn e q C) : PIn e (fun a => p a ∨ q a) C :=
  (pIn_co.1 (hp.not.and hq.not)).congr fun a => by tauto

/-- A condition on a value that may be missing. -/
theorem PIn.exists_eq_some {r : ∀ a, β a → Prop} {o : ∀ a, Option (β a)} (ho : PTime e o)
    (h : PIn (ext e β) (fun x => r x.1 x.2) C) : PIn e (fun a => ∃ b, o a = some b ∧ r a b) C := by
  obtain ⟨L, hL, f, hf, eq⟩ := h
  refine (PIn.guard (PDec.ne ho .none) (.of_mem hL (ho.optionElim (.const []) (f := fun a b => f ⟨a, b⟩) hf))).congr
    fun a => ?_
  cases o a with
  | none => simp
  | some b => simpa using eq ⟨a, b⟩

theorem PIn.bexList {r : ∀ a, β a → Prop} {l : ∀ a, List (β a)} (hl : PTime e l)
    (h : PIn (ext e β) (fun x => r x.1 x.2) C) : PIn e (fun a => ∃ b ∈ l a, r a b) C := by
  have item : PIn (ext e fun _ => ℕ) (fun x => ∃ b, (l x.1)[x.2]? = some b ∧ r x.1 b) C :=
    .exists_eq_some (by ptime) (h.pull (fun x : Σ x : Σ _ : α, ℕ, β x.1 => ⟨x.1.1, x.2⟩) (ptree_ext.ext_map β))
  refine (Robust.any (r := fun a i => ∃ b, (l a)[i]? = some b ∧ r a b) hl.length item).congr fun a => ⟨?_, ?_⟩
  · rintro ⟨b, mem, hb⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    exact ⟨i, hi, _, List.getElem?_eq_getElem hi, hb⟩
  · exact fun ⟨_, _, b, eq, hb⟩ => ⟨b, List.mem_of_getElem? eq, hb⟩

theorem PIn.ballList {r : ∀ a, β a → Prop} {l : ∀ a, List (β a)} (hl : PTime e l)
    (h : PIn (ext e β) (fun x => r x.1 x.2) C) : PIn e (fun a => ∀ b ∈ l a, r a b) C :=
  (pIn_co.1 (PIn.bexList (r := fun a b => ¬r a b) hl h.not)).congr fun a => by simp

theorem PIn.all [∀ a, Finite (β a)] {r : ∀ a, β a → Prop} (hβ : Listed e β)
    (h : PIn (ext e β) (fun x => r x.1 x.2) C) : PIn e (fun a => ∀ b, r a b) C :=
  (h.ballList (PTime.allOf hβ)).congr fun a => by simp

theorem PIn.ex [∀ a, Finite (β a)] {r : ∀ a, β a → Prop} (hβ : Listed e β)
    (h : PIn (ext e β) (fun x => r x.1 x.2) C) : PIn e (fun a => ∃ b, r a b) C :=
  (h.bexList (PTime.allOf hβ)).congr fun a => by simp

end

@[simp] theorem co_P : co P = P := (co_subset_comm.2 P_subset).antisymm P_subset

/-! ## Sets of typed instances, reductions and hardness -/

section
variable {X Y Z : Type} [Coded X] [Coded Y] [Coded Z] {A : Set X} {B : Set Y} {B' : Set Z}

@[simp] theorem encode_mem_language {x : X} : encode x ∈ language A ↔ x ∈ A :=
  ⟨fun ⟨_, h, eq⟩ => encode_injective eq ▸ h, fun h => ⟨x, h, rfl⟩⟩

theorem PIn.of_language {f : α → X} (h : language A ∈ C) (hf : PTime e f) : PIn e (fun a => f a ∈ A) C :=
  (PIn.of_mem h hf.encode).congr fun _ => encode_mem_language.symm

theorem PIn.language_mem [Robust C] (h : PIn enc (· ∈ A) C)
    (hX : Recognized (enc : List Bool → Tree) fun _ => X := by ptime) : language A ∈ C := by
  have test : PIn (ext (enc : List Bool → Tree) fun _ => X) (fun x => encode x.2 = x.1 ∧ x.2 ∈ A) C :=
    .guard (by ptime) (h.pull _ (PTime.var (ι := fun _ => X)))
  refine Robust.mem ((PIn.exists_eq_some (r := fun s x => encode x = s ∧ x ∈ A) (PTime.ofPrefix hX .self) test).congr
    fun s => ⟨?_, fun ⟨x, _, eq, hx⟩ => ⟨x, hx, eq⟩⟩)
  rintro ⟨x, hx, rfl⟩
  exact ⟨x, ofPrefix_encode x, rfl, hx⟩

theorem KarpReduces.refl (A : Set X) : A ≤ₚ A := ⟨_, PTime.self.polyTime, fun _ => .rfl⟩

theorem KarpReduces.trans (h : A ≤ₚ B) (h' : B ≤ₚ B') : A ≤ₚ B' :=
  let ⟨f, hf, eq⟩ := h
  let ⟨_, hg, eq'⟩ := h'
  ⟨_, (hg.ptime.pull f hf.ptime).polyTime, fun a => (eq a).trans (eq' _)⟩

theorem karpReduces_language (A : Set X) : A ≤ₚ language A :=
  ⟨_, PTime.self.encode.polyTime, fun _ => encode_mem_language.symm⟩

theorem KarpReduces.compl (h : A ≤ₚ B) : Aᶜ ≤ₚ Bᶜ := h.imp fun _ k => ⟨k.1, fun a => not_congr (k.2 a)⟩

theorem KarpReduces.pIn (h : A ≤ₚ B) (hB : PIn enc (· ∈ B) C) : PIn enc (· ∈ A) C :=
  let ⟨f, hf, eq⟩ := h
  (hB.pull f hf.ptime).congr eq

theorem KarpReduces.polyDecidable (h : A ≤ₚ B) (hB : PolyDecidable B) : PolyDecidable A :=
  (pIn_P.1 (h.pIn hB.pdec.pIn)).polyDecidable

theorem KarpReduces.mem [Robust C] {L L' : Lang} (h : L ≤ₚ L') (hL : L' ∈ C) : L ∈ C :=
  Robust.mem (h.pIn (mem_iff_pIn.1 hL))

theorem HardFor.trans (h : HardFor C A) (r : A ≤ₚ B) : HardFor C B := fun L hL => (h L hL).trans r

theorem HardFor.compl (h : HardFor C A) : HardFor (co C) Aᶜ := fun L hL => compl_compl L ▸ (h _ hL).compl

/-- Every predicate of the class, on any data, reduces to a hard problem. -/
theorem HardFor.exists_reduction (h : HardFor C A) (hp : PIn e p C) : ∃ f : α → X, PTime e f ∧ ∀ a, p a ↔ f a ∈ A := by
  obtain ⟨L, hL, f, hf, eq⟩ := hp
  obtain ⟨g, hg, eq'⟩ := h L hL
  exact ⟨_, hg.ptime.pull f hf, fun a => (eq a).trans (eq' _)⟩

theorem HardFor.subset [Robust D] (h : HardFor C A) (hA : PIn enc (· ∈ A) D) : C ⊆ D :=
  fun L hL => Robust.mem ((h L hL).pIn hA)

end

end Complexity
