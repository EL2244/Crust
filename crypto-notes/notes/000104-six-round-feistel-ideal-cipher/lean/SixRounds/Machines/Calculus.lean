import SixRounds.Machine
import SixRounds.Machines.Tactic

/-!
# Functions that take constant time

We write the steps of a machine as ordinary functions, one for each alphabet `A i` of a family. Such a function takes
`ConstTime` if a single operation computes it for all `i`, on the codes of its argument and its value. This file has the rules
for tuples, options, tests, numbers and words.
-/

noncomputable section
namespace SixRounds

variable {ι : Type 1} (A : ι → Alphabet) {α β γ : ι → Type}

/-- The way in which a machine stores the values of a type. -/
class Rep (α : ι → Type) where
  shape : Shape
  code : ∀ i, α i → shape.Data (A i)

namespace Rep

/-- The data of a shape are stored as they are. -/
@[instance_reducible] def self (a : Shape) : Rep A fun i => a.Data (A i) := ⟨a, fun _ x => x⟩

/-- A value is stored as its image under `f`. -/
@[instance_reducible] def comap [Rep A β] (f : ∀ i, α i → β i) : Rep A α := ⟨shape A β, fun i x => code i (f i x)⟩

instance bit : Rep A fun _ => Bool := ⟨.bit, fun _ x => x⟩
instance number : Rep A fun _ => ℕ := ⟨.number, fun _ x => x⟩
instance fin {n : ℕ} : Rep A fun _ => Fin n := ⟨.number, fun _ x => x.val⟩
instance key : Rep A fun i => (A i).Key := ⟨.key, fun _ x => x⟩
instance word : Rep A fun i => (A i).Word := ⟨.word, fun _ x => x⟩
instance tape : Rep A fun i => List (A i).Word := ⟨.tape, fun _ x => x⟩
instance pair [Rep A α] [Rep A β] : Rep A fun i => α i × β i := ⟨shape A α ⊗ shape A β, fun i x => (code i x.1, code i x.2)⟩
instance option [Rep A α] : Rep A fun i => Option (α i) := ⟨.option (shape A α), fun i x => x.map (code i)⟩

end Rep

variable [Rep A α] [Rep A β] [Rep A γ]

/-- One operation computes all the functions `f i`. -/
def ConstTime (f : ∀ i, α i → β i) : Prop :=
  ∃ g, IsOperation (Rep.shape A α) (Rep.shape A β) g ∧ ∀ i x, g (A i) (Rep.code i x) = Rep.code i (f i x)

/-- One operation decides all the predicates `p i`. -/
def ConstTest (p : ∀ i, α i → Prop) : Prop := ∃ f : ∀ i, α i → Bool, ConstTime A f ∧ ∀ i x, f i x = true ↔ p i x

variable {A} {m n : ∀ i, α i → ℕ} {u v : ∀ i, α i → Bool} {p q : ∀ i, α i → Prop}

theorem ConstTest.congr (h : ConstTest A p) (iff : ∀ i x, p i x ↔ q i x) : ConstTest A q :=
  h.imp fun _ h => ⟨h.1, fun i x => (h.2 i x).trans (iff i x)⟩

namespace ConstTime
variable {f f' : ∀ i, α i → β i}

theorem congr (h : ConstTime A f) (eq : ∀ i x, f i x = f' i x) : ConstTime A f' :=
  h.imp fun _ h => ⟨h.1, fun i x => eq i x ▸ h.2 i x⟩

theorem comp {g : ∀ i, β i → γ i} (hg : ConstTime A g) (hf : ConstTime A f) : ConstTime A fun i x => g i (f i x) :=
  have ⟨_, g, hg⟩ := hg
  have ⟨_, f, hf⟩ := hf
  ⟨_, f.comp g, fun i x => by simp only [hf, hg]⟩

/-! ## Tuples and options -/

@[const_time] theorem var : ConstTime A fun i (x : α i) => x := ⟨_, .id, fun _ _ => rfl⟩

@[const_time] theorem pair {g : ∀ i, α i → γ i} (hf : ConstTime A f) (hg : ConstTime A g) :
    ConstTime A fun i x => (f i x, g i x) :=
  have ⟨_, g, hg⟩ := hg
  have ⟨_, f, hf⟩ := hf
  ⟨_, f.both g, fun i x => Prod.ext (hf i x) (hg i x)⟩

@[const_time] theorem fst {f : ∀ i, α i → β i × γ i} (h : ConstTime A f) : ConstTime A fun i x => (f i x).1 :=
  comp (g := fun _ x => x.1) ⟨_, .fst, fun _ _ => rfl⟩ h

@[const_time] theorem snd {f : ∀ i, α i → β i × γ i} (h : ConstTime A f) : ConstTime A fun i x => (f i x).2 :=
  comp (g := fun _ x => x.2) ⟨_, .snd, fun _ _ => rfl⟩ h

/-- A loop with a fixed number of turns can be written out. -/
@[const_time] theorem iterate {g : ∀ i, α i → β i → β i} (k : ℕ) (hg : ConstTime A fun i (x : α i × β i) => g i x.1 x.2)
    (hf : ConstTime A f) : ConstTime A fun i x => (g i x)^[k] (f i x) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (hg.comp (var.pair hf))

@[const_time] theorem nothing : ConstTime A fun i (_ : α i) => (none : Option (β i)) := ⟨_, .nothing, fun _ _ => rfl⟩

@[const_time] theorem just (h : ConstTime A f) : ConstTime A fun i x => some (f i x) :=
  comp (g := fun _ => some) ⟨_, .just, fun _ _ => rfl⟩ h

variable {o : ∀ i, α i → Option (β i)}

@[const_time] theorem cases {g : ∀ i, α i → Option (β i) → γ i} (ho : ConstTime A o) (h₀ : ConstTime A fun i x => g i x none)
    (h₁ : ConstTime A fun i (x : α i × β i) => g i x.1 (some x.2)) : ConstTime A fun i x => onOption (o i x) (g i x) := by
  obtain ⟨_, g₀, h₀⟩ := h₀
  obtain ⟨_, g₁, h₁⟩ := h₁
  refine comp (g := fun i (x : α i × Option (β i)) => g i x.1 x.2) ⟨_, g₀.elim g₁, ?_⟩ (var.pair ho)
  rintro i ⟨x, _ | y⟩
  exacts [h₀ i x, h₁ i (x, y)]

@[const_time] theorem getD (ho : ConstTime A o) (hf : ConstTime A f) : ConstTime A fun i x => (o i x).getD (f i x) :=
  cases (g := fun i x o => o.getD (f i x)) ho hf var.snd

/-! ## Numbers and tests -/

@[const_time] theorem number (c : ℕ) : ConstTime A fun i (_ : α i) => c := ⟨_, .constant c, fun _ _ => rfl⟩

@[const_time] theorem plus (h : ConstTime A n) (c : ℕ) : ConstTime A fun i x => n i x + c :=
  comp (g := fun _ (x : ℕ) => x + c) ⟨_, .increment c, fun _ _ => rfl⟩ h

@[const_time] theorem minus (hm : ConstTime A m) (hn : ConstTime A n) : ConstTime A fun i x => m i x - n i x :=
  comp (g := fun _ (x : ℕ × ℕ) => x.1 - x.2) ⟨_, .minus, fun _ _ => rfl⟩ (hm.pair hn)

@[const_time] theorem lt (hm : ConstTime A m) (hn : ConstTime A n) : ConstTest A fun i x => m i x < n i x :=
  ⟨_, comp (g := fun _ (x : ℕ × ℕ) => decide (x.1 < x.2)) ⟨_, .less, fun _ _ => rfl⟩ (hm.pair hn), by simp⟩

@[const_time] theorem ite {dec : ∀ i x, Decidable (p i x)} (hp : ConstTest A p) (h : ConstTime A f) (h' : ConstTime A f') :
    ConstTime A fun i x => @ite _ (p i x) (dec i x) (f i x) (f' i x) :=
  have ⟨_, hv, iff⟩ := hp
  (comp (g := fun i (x : Bool × β i × β i) => bif x.1 then x.2.1 else x.2.2)
    ⟨_, .select, by rintro i ⟨_ | _, _⟩ <;> rfl⟩ (hv.pair (h.pair h'))).congr fun i x => by simp only [cond_eq_ite, iff]

@[const_time] theorem _root_.SixRounds.ConstTest.not (h : ConstTest A p) : ConstTest A fun i x => ¬p i x :=
  ((ite (dec := fun _ _ => Classical.dec _) h (number 1) (number 0)).lt (number 1)).congr (by simp)

@[const_time] theorem _root_.SixRounds.ConstTest.and (hp : ConstTest A p) (hq : ConstTest A q) :
    ConstTest A fun i x => p i x ∧ q i x :=
  have ⟨_, hu, iff⟩ := hp
  have ⟨_, hv, iff'⟩ := hq
  ⟨_, ite (dec := fun _ _ => Classical.dec _) hp hv hu, fun i x => by split_ifs <;> simp [*]⟩

@[const_time] theorem _root_.SixRounds.ConstTest.or (hp : ConstTest A p) (hq : ConstTest A q) :
    ConstTest A fun i x => p i x ∨ q i x := (hp.not.and hq.not).not.congr fun _ _ => by tauto

@[const_time] theorem le (hm : ConstTime A m) (hn : ConstTime A n) : ConstTest A fun i x => m i x ≤ n i x :=
  (hn.lt hm).not.congr (by simp)

@[const_time] theorem eq (hm : ConstTime A m) (hn : ConstTime A n) : ConstTest A fun i x => m i x = n i x :=
  ((hm.le hn).and (hn.le hm)).congr fun _ _ => by omega

@[const_time] theorem min (hm : ConstTime A m) (hn : ConstTime A n) : ConstTime A fun i x => min (m i x) (n i x) :=
  (hm.minus (hm.minus hn)).congr fun _ _ => by omega

@[const_time] theorem bit (c : Bool) : ConstTime A fun i (_ : α i) => c :=
  have ⟨_, h, iff⟩ := (number (A := A) (α := α) 0).lt (number c.toNat)
  h.congr fun i x => by cases c <;> simpa using iff i x

@[const_time] theorem holds (h : ConstTime A v) : ConstTest A fun i x => v i x = true := ⟨v, h, fun _ _ => .rfl⟩

@[const_time] theorem not (h : ConstTime A v) : ConstTime A fun i x => !v i x :=
  (ite (dec := inferInstance) h.holds (bit false) (bit true)).congr (by simp)

@[const_time] theorem isNone (h : ConstTime A o) : ConstTest A fun i x => o i x = none :=
  ⟨_, cases (g := fun _ _ o => o.isNone) h (bit true) (bit false), by simp [onOption]⟩

section
variable {k : ℕ} {a b : ∀ i, α i → Fin k}

@[const_time] theorem index (c : Fin k) : ConstTime A fun i (_ : α i) => c := number c.val

@[const_time] theorem val (h : ConstTime A a) : ConstTime A fun i x => (a i x).val := h

@[const_time] theorem fin {lt : ∀ i x, n i x < k} (h : ConstTime A n) : ConstTime A fun i x => Fin.mk (n i x) (lt i x) := h

@[const_time] theorem succ (h : ConstTime A a) : ConstTime A fun i x => (a i x).succ := h.val.plus 1

@[const_time] theorem eq_index (ha : ConstTime A a) (hb : ConstTime A b) : ConstTest A fun i x => a i x = b i x :=
  (ha.val.eq hb.val).congr fun _ _ => Fin.val_inj

end

/-! ## Words, keys and the tape -/

variable {y z : ∀ i, α i → (A i).Word} {k : ∀ i, α i → (A i).Key} {ρ : ∀ i, α i → List (A i).Word}

@[const_time] theorem zero : ConstTime A fun i (_ : α i) => (0 : (A i).Word) := ⟨_, .zero, fun _ _ => rfl⟩

@[const_time] theorem add (hy : ConstTime A y) (hz : ConstTime A z) : ConstTime A fun i x => y i x + z i x :=
  comp (g := fun i (x : (A i).Word × (A i).Word) => x.1 + x.2) ⟨_, .add, fun _ _ => rfl⟩ (hy.pair hz)

@[const_time] theorem neg (h : ConstTime A y) : ConstTime A fun i x => -y i x :=
  comp (g := fun i (x : (A i).Word) => -x) ⟨_, .neg, fun _ _ => rfl⟩ h

@[const_time] theorem sub (hy : ConstTime A y) (hz : ConstTime A z) : ConstTime A fun i x => y i x - z i x :=
  (hy.add hz.neg).congr fun _ _ => (sub_eq_add_neg ..).symm

@[const_time] theorem roundKey (hn : ConstTime A n) (hk : ConstTime A k) :
    ConstTime A fun i x => (A i).roundKey (n i x) (k i x) :=
  comp (g := fun i (x : ℕ × (A i).Key) => (A i).roundKey x.1 x.2) ⟨_, .roundKey, fun _ _ => rfl⟩ (hn.pair hk)

@[const_time] theorem keyOf (hn : ConstTime A n) (hy : ConstTime A y) : ConstTime A fun i x => (A i).keyOf (n i x) (y i x) :=
  comp (g := fun i (x : ℕ × (A i).Word) => (A i).keyOf x.1 x.2) ⟨_, .keyOf, fun _ _ => rfl⟩ (hn.pair hy)

theorem draw (h : ConstTime A ρ) : ConstTime A fun i x => ((ρ i x).head?, (ρ i x).tail) :=
  comp (g := fun i (ρ : List (A i).Word) => (ρ.head?, ρ.tail)) ⟨_, .draw, fun _ ρ => by cases ρ <;> rfl⟩ h

@[const_time] theorem head? (h : ConstTime A ρ) : ConstTime A fun i x => (ρ i x).head? := h.draw.fst

@[const_time] theorem tail (h : ConstTime A ρ) : ConstTime A fun i x => (ρ i x).tail := h.draw.snd

@[const_time] theorem headD (h : ConstTime A ρ) (hy : ConstTime A y) : ConstTime A fun i x => (ρ i x).headD (y i x) :=
  (h.head?.getD hy).congr (by simp)

end ConstTime
end SixRounds
